import Rules

open Rules

theorem join_length (a b : String) : (join_label a b).length = a.length + b.length := by
  simp [join_label] at * <;> grind

theorem display_nonempty (s : String) : (display_label s).isEmpty = false := by
  simp [display_label] at * <;> grind

theorem before_m_example : before_m "alice" = true := by decide

theorem ordered_reflexive : ordered "ab" "ab" = true := by decide

theorem price_label_example : price_label "tea" 250 = "tea: 250" := by decide

theorem price_label_negative : price_label "gap" (-3) = "gap: -3" := by decide

theorem receipt_example : receipt "tea" (-250) = "tea: -250 (250)" := by decide

theorem plain_quote_example : plain_quote "x" = "<x>" := by decide
theorem backwards_text_example : backwards_text "abc" = "cba" := by decide

theorem compare_text_example : compare_text "a" "b" = -1 := by decide

theorem dashed_example : dashed ["a", "", "bc"] = "a-bc" := by decide
theorem dashed_empty : dashed [] = "" := by decide
theorem shout_example : shout ["a", "b"] = ["a!", "b!"] := by decide
theorem glued_example : glued ["ab", "cde", "f"] = "abf" := by decide
theorem same_as_greeting_example : same_as_greeting? ["hi", "there"] = true := by decide

theorem shout_length (xs : List String) : (shout xs).length = xs.length := by
  simp [shout]

theorem pick_length (xs : List String) (n : Int) : (pick xs n).length ≤ xs.length := by
  simp [pick]
  split <;> simp

theorem longer_than_negative : longer_than ["ab", "cd"] (-1) = 0 := by decide

theorem letters_example : letters "ab" = ["a", "b"] := by decide
theorem spaced_example : spaced "abc" = "a b c" := by decide

theorem split_commas_example : split_commas "a,b,,c,," = ["a", "b", "", "c"] := by decide_cbv
theorem split_commas_empty : split_commas "" = [] := by decide_cbv
theorem split_commas_only : split_commas ",," = [] := by decide_cbv
theorem field_count_example : field_count "a,,b," = 2 := by decide_cbv

theorem backwards_example : backwards ["a", "b", "c"] = ["c", "b", "a"] := by decide
theorem palindromic_example : palindromic? ["a", "", "a"] = true := by decide
theorem flipped_path_example : flipped_path "usr/local/bin" = "bin/local/usr" := by decide_cbv

theorem backwards_length (xs : List String) : (backwards xs).length = xs.length := by
  simp [backwards]

theorem backwards_backwards (xs : List String) : backwards (backwards xs) = xs := by
  simp [backwards]

theorem same_chars_example : same_chars? "ab" "ab" = true := by decide
theorem split_bab_example : split_bab "ababab" = ["a", "ab"] := by decide_cbv

theorem cleared_example : cleared ["a"] = [] := by decide

theorem first_name_example : first_name ["a", "b"] = "a" := by decide
theorem first_name_empty : first_name [] = "" := by decide
theorem last_name_example : last_name ["a", "b"] = "b" := by decide
theorem last_name_empty : last_name [] = "none" := by decide
theorem name_at_example : name_at ["a", "b", "c"] 1 = "b" := by decide
theorem name_at_outside : name_at ["a"] 3 = "?" := by decide
theorem newest_example : newest ["a", "b"] = "b" := by decide
theorem last_field_example : last_field "a,b,,c,," = "c" := by decide_cbv
theorem first_length_example : first_length ["abc"] = 3 := by decide

theorem first_name_head (x : String) (xs : List String) : first_name (x :: xs) = x := by
  simp [first_name]

theorem pair_joined_example : pair_joined "a" "b" = "a+b" := by decide

theorem mixed_size_example (s : String) (n : Int) : mixed_size s n = 3 := by
  simp [mixed_size]

theorem id_list_example : id_list [1, 2, 10] = "1,2,10" := by decide

theorem labels_length (ids : List Int) : (labels ids).length = ids.length := by
  simp [labels]

theorem parity_names_example : parity_names [1, 2] = ["odd", "even"] := by decide

theorem appended_size (names : List String) (name : String) : (appended names name).length = names.length + 1 := by
  simp [appended]

theorem appended_example : appended ["a"] "b" = ["a", "b"] := by decide

theorem name_or_unknown_example : name_or_unknown ["a", "b"] (-1) = "b" := by decide
theorem name_or_unknown_missing : name_or_unknown ["a"] 3 = "?" := by decide
theorem top_two_example : top_two ["a", "b", "c"] = ["a", "b"] := by decide
theorem bottom_two_example : bottom_two ["a", "b", "c"] = ["b", "c"] := by decide
theorem top_two_length (names : List String) : (top_two names).length <= 2 := by
  simp [top_two]
  omega

theorem name_or_unknown_before_start : name_or_unknown ["a", "b"] (-3) = "?" := by decide

theorem total_chars_weighted_example : total_chars_weighted ["ab", "c"] [3, 4] = 10 := by decide
theorem total_chars_weighted_mismatch : total_chars_weighted ["ab"] [] = 0 := by decide
theorem name_scores_example : name_scores ["ab", "c"] [3, 4] = [5, 5] := by decide
theorem long_names_count_example : long_names_count ["ab", "c"] [1, 4] = 1 := by decide
theorem all_named_ages_example : all_named_ages? ["ab", "c"] [1, 4] = true := by decide
theorem some_named_age_example : some_named_age? ["bob"] [2] = true := by decide
theorem no_named_age_example : no_named_age? ["ab", ""] [1, 4] = false := by decide

theorem name_scores_length (names : List String) (weights : List Int) (h : names.length = weights.length) :
    (name_scores names weights).length = names.length := by
  simp [name_scores, h]

theorem known_name_example : known_name? ["a", "b"] "b" = true := by decide
theorem name_count_example : name_count ["a", "b", "a"] "a" = 2 := by decide
theorem name_position_example : name_position ["a", "b"] "b" = 1 := by decide
theorem name_position_missing : name_position ["a"] "z" = -1 := by decide
theorem after_first_example : after_first ["a", "b"] = ["b"] := by decide
theorem first_three_length (names : List String) : (first_three names).length <= 3 := by
  simp [first_three]
  omega

theorem name_slot_example : name_slot ["a", "b"] "b" = 1 := by decide
theorem take_names_example : take_names ["a", "b", "c"] 2 = ["a", "b"] := by decide
theorem drop_names_example : drop_names ["a", "b", "c"] 2 = ["c"] := by decide
-- Not decide: String order is not reducible by the kernel; values are checked against Ruby.
theorem sorted_names_length (names : List String) : (sorted_names names).length = names.length := by
  simp [sorted_names, List.length_mergeSort]
theorem distinct_names_example : distinct_names ["b", "a", "b"] = ["b", "a"] := by decide
theorem alphabetical_first_empty : alphabetical_first [] = "" := by decide

theorem distinct_first_example : distinct_first ["b", "a", "b"] = "b" := by decide

theorem with_name_example : with_name ["a"] "b" = ["a", "b"] := by decide
theorem pushed_example : pushed "x" 3 = ["x", "x", "x"] := by decide +kernel
theorem bracketed_example : bracketed ["a", "b"] = ["[", "a", "b", "]"] := by decide
