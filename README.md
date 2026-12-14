# Calcite

**Ruby の裏に、Lean が見える。**

透明な方解石の一種、氷州石を通して文字を見ると、光が二つに分かれ、文字が二重に見えます。Calcite という名前には、この複屈折のように、Ruby の実装を通して同じ計算の Lean での姿が見えるという意味を込めました。

Ruby の純粋関数を Lean 4 の定義に変換し、契約コメントを定理にする小さなコンパイラです。Prism で構文を解析し、変換中に入力 Ruby は実行しません。Lean で定理を証明した後、[dak2/lydite](https://github.com/dak2/lydite) で同じ定義から Ruby と RBS を生成できます。

## まず動かす

Ruby 4.0 と標準添付の Prism を使います。変換だけなら Lean は不要です。出力先には存在しないディレクトリを指定してください。手で書き加えた証明を保護するため上書きしません。

```sh
bin/calcite examples/pricing.rb model
cat model/Rules.lean model/Proofs.lean
```

同梱した変換済みの例は Ruby だけで動きます。

```sh
ruby -r ./out/rules -e 'p Rules.checkout(3000, 800, false)'  # 2700
```

## 証明から再コンパイルまで

[elan](https://github.com/leanprover/elan) を導入し、プロジェクト直下で次を実行します。確認した組み合わせは Ruby 4.0.10、Lean 4.36.0、以下の Lydite コミットです。

```sh
elan toolchain install leanprover/lean4:v4.36.0
git clone https://github.com/dak2/lydite.git vendor/lydite
(cd vendor/lydite && git checkout 981ca217a69bc26659a2e305dfd7b0d294d73bc0 && lake build)
export PATH="$PWD/vendor/lydite/.lake/build/bin:$PATH"
bin/calcite --verify examples/pricing.rb checked
bin/calcite --roundtrip examples/pricing.rb verified
ruby -r ./verified/out/rules -e 'p Rules.checkout(3000, 800, true)'  # 2200
ruby test/run.rb
```

- 通常は Lake プロジェクトと再ビルド用の compile.sh を生成します。
- `--verify` は `lake build Proofs` まで実行します。
- `--roundtrip` はさらに Lydite を呼び、out/rules.rb と out/rules.rbs を作ります。検証モードではファイル全体で少なくとも1件の事後条件が必要です。契約のない補助関数も出力されます。
- 自動証明は `simp` と `grind` を試します。失敗したら反例や前提の不足を検討し、必要に応じて Proofs.lean の証明を手で補い、出力先で `sh compile.sh` を実行してください。定理そのものを弱めたり `sorry` や公理で埋めたりすると保証は変わります。手動再ビルドに失敗した場合、以前の out が残ることがあります。

## 契約を書く

```ruby
#: (Integer, Integer) -> Integer
# requires: price >= 0
# requires: coupon >= 0
# ensures: result >= 0
# ensures: result <= price
# ensures: coupon >= price || result + coupon == price
def discounted(price, coupon)
  balance = price - coupon
  balance < 0 ? 0 : balance
end
```

メソッド直前に空行を挟まず、型、前提、事後条件の順に書きます。型は RBS 風の位置引数表記です。各契約は1行の真偽式で、引数は呼び出し時の値、`result` は戻り値です。前提はすべての事後条件に適用されます。事後条件ごとに独立した定理が生成されます。例では「価格とクーポンが非負なら、値引き後は0以上かつ元の価格以下で、クーポンが価格未満ならその額だけ下がる」を任意の整数について証明します。

型だけを書いて既存の計算を Lean に移し、後から性質を追加することもできます。業務上どんな性質が必要かは利用者が指定します。Rules.lean の関数を別の Lean ファイルから `import Rules` して、コメントの構文を超える定理を書いても構いません。

## 対応範囲

- トップレベルの snake_case メソッドと必須位置引数。引数名 result は予約済み。先に定義した関数をレシーバなしで呼べます。
- Integer → Int、bool → Bool。整数リテラル、true、false、加減乗算、単項マイナス、大小比較、同型の等値・不等値、真偽値の論理演算。
- ローカル代入、末尾の式または return、先頭や途中の `return 値 if 条件` と unless、両分岐が単一式の if/elsif/else、unless/else、三項演算子。
- クラス、動的ディスパッチ、再帰、配列、文字列、nil、I/O、例外、ループ、除算や剰余などは未対応です。条件に整数を渡す Ruby の truthiness も拒否します。既存アプリからは対象の計算を独立したメソッドに切り出してください。

## 保証の境界

Lean が検査するのは **生成した定義が、指定した前提の下で各事後条件を満たすこと** です。前提が矛盾すると定理が自明になるため、前提もレビューしてください。前提は実行時のチェックにはなりません。Ruby の組み込み演算や呼び出し先が再定義されないことを仮定します。Calcite と Lydite 自体の意味保存は未証明です。Ruby に証明項は含まれません。レビュー用に入力、Rules.lean、Proofs.lean、ツールのバージョンと生成物を一緒に保存してください。

test/run.rb は実際に両例を再変換し、8件の定理を Lean で検査し、負数、100ビットを超える整数、送料の境界を含む288ケースで元の実装と再生成した Ruby を比較します。未対応入力の拒否と、偽の契約で Ruby の出力前に止まることも確認します。
