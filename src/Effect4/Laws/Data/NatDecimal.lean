import Effect4.Data.NatDecimal
import Effect4.Laws.Auto.Inversion

/-! Exact decimal natural text, serving `collection-term-print-read` and `printed-modules`.
The retraction covers every natural. Exactness requires only a successful read.
Tuple projection consumes both laws; variable and service-key laws share the byte decoder.
These helpers serve R2/R3 and make no target-number or host-execution claim. -/

namespace Effect4.Data.NatDecimal

theorem decodeBytes_append (bs : List UInt8) (b : UInt8) :
    decodeBytes (bs ++ [b]) = decodeBytes bs * 10 + digitOfByte b := by
  simp only [decodeBytes, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem utf8_digitChar : ∀ m, m < 10 →
    String.utf8EncodeChar (Nat.digitChar m) = [UInt8.ofNat (48 + m)] := by decide

theorem digitOfByte_digit : ∀ m, m < 10 → digitOfByte (UInt8.ofNat (48 + m)) = m := by decide

theorem toDigitsCore_append (fuel : Nat) : ∀ (n : Nat) (ds : List Char), n < fuel →
    Nat.toDigitsCore 10 fuel n ds = Nat.toDigitsCore 10 fuel n [] ++ ds := by
  induction fuel with
  | zero => intro n ds h; omega
  | succ fuel ih =>
    intro n ds hn
    simp only [Nat.toDigitsCore]
    by_cases h0 : n / 10 = 0
    · simp only [h0, ite_true, List.cons_append, List.nil_append]
    · simp only [h0, ite_false]
      rw [ih (n / 10) (Nat.digitChar (n % 10) :: ds) (by omega),
        ih (n / 10) [Nat.digitChar (n % 10)] (by omega), List.append_assoc]
      rfl

theorem decodeBytes_toDigitsCore (fuel : Nat) : ∀ n, n < fuel →
    decodeBytes ((Nat.toDigitsCore 10 fuel n []).flatMap String.utf8EncodeChar) = n := by
  induction fuel with
  | zero => intro n h; omega
  | succ fuel ih =>
    intro n hn
    have hm : n % 10 < 10 := Nat.mod_lt _ (by decide)
    simp only [Nat.toDigitsCore]
    by_cases h0 : n / 10 = 0
    · simp only [h0, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        utf8_digitChar _ hm]
      simp only [decodeBytes, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
        digitOfByte_digit _ hm]
      omega
    · simp only [h0, ite_false]
      rw [toDigitsCore_append fuel (n / 10) [Nat.digitChar (n % 10)] (by omega),
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        utf8_digitChar _ hm, decodeBytes_append, ih (n / 10) (by omega), digitOfByte_digit _ hm]
      omega

theorem decodeBytes_repr (n : Nat) : decodeBytes (Nat.repr n).toByteArray.data.toList = n := by
  rw [Nat.repr, String.toByteArray_ofList, List.utf8Encode, List.toList_data_toByteArray,
    Nat.toDigits]
  exact decodeBytes_toDigitsCore (n + 1) n (Nat.lt_succ_self n)

/-- Every byte of a decimal natural is a digit's, so none is a byte that is no digit's. A step of
`repr_bytes_ne`. -/
theorem digits_ne {c : UInt8} (apart : ∀ m, m < 10 → UInt8.ofNat (48 + m) ≠ c) (fuel : Nat) :
    ∀ n, n < fuel → ∀ b ∈ (Nat.toDigitsCore 10 fuel n []).flatMap String.utf8EncodeChar, b ≠ c := by
  induction fuel with
  | zero => intro n h; omega
  | succ fuel ih =>
    intro n hn b hb
    have hm : n % 10 < 10 := Nat.mod_lt _ (by decide)
    simp only [Nat.toDigitsCore] at hb
    by_cases h0 : n / 10 = 0
    · simp only [h0, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        utf8_digitChar _ hm, List.mem_singleton] at hb
      exact hb ▸ apart _ hm
    · simp only [h0, ite_false] at hb
      rw [toDigitsCore_append fuel (n / 10) [Nat.digitChar (n % 10)] (by omega),
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        utf8_digitChar _ hm, List.mem_append, List.mem_singleton] at hb
      rcases hb with earlier | last
      · exact ih (n / 10) (by omega) b earlier
      · exact last ▸ apart _ hm

/-- **A byte that is no digit's is no byte of a decimal natural**: the minus sign of an integer
(`repr_bytes`) and the mark of a minted name (`mint_inj`, `src/Effect4/Laws/Step/Reading.lean`). -/
theorem repr_bytes_ne {c : UInt8} (apart : ∀ m, m < 10 → UInt8.ofNat (48 + m) ≠ c) (n : Nat) :
    ∀ b ∈ (Nat.repr n).toByteArray.data.toList, b ≠ c := by
  rw [Nat.repr, String.toByteArray_ofList, List.utf8Encode, List.toList_data_toByteArray,
    Nat.toDigits]
  exact digits_ne apart (n + 1) n (Nat.lt_succ_self n)

/-- A decimal natural starts with a digit, never with a minus sign: a reader of integers tells the two
signs apart by the first byte. Its consumer is `readInteger_repr` (`Laws/Schema/DocumentJson.lean`). -/
theorem repr_bytes (n : Nat) : ∃ b rest, (Nat.repr n).toByteArray.data.toList = b :: rest ∧ b ≠ 45 := by
  have digits := repr_bytes_ne (c := 45) (by decide) n
  cases bytes : (Nat.repr n).toByteArray.data.toList with
  | nil =>
    have zero := decodeBytes_repr n
    rw [bytes] at zero
    cases (zero : 0 = n)
    cases bytes
  | cons b rest => exact ⟨b, rest, rfl, digits b (bytes ▸ List.mem_cons_self)⟩

/-- `Nat.repr` is injective, read from the bytes: `decodeBytes` reads the number back
(`decodeBytes_repr`). The string layer's injectivity lemmas reach `Classical.choice` on this
toolchain (they go through `String.toList`). Binder names (`Var.name_inj`,
`src/Effect4/Laws/Codegen/ReadLeaf.lean`) and minted names (`mint_inj`,
`src/Effect4/Laws/Step/Reading.lean`) read it. -/
theorem repr_inj {a b : Nat} (h : Nat.repr a = Nat.repr b) : a = b := by
  have := congrArg (fun s => decodeBytes s.toByteArray.data.toList) h
  simpa only [decodeBytes_repr] using this

theorem read_repr (n : Nat) : read (Nat.repr n) = some n := by
  simp only [read, decodeBytes_repr, ↓reduceIte]

theorem read_exact {text : String} {n : Nat} (h : read text = some n) : Nat.repr n = text := by
  simp only [read] at h
  split at h
  · next heq => cases h; exact heq.symm
  · exact nomatch h

end Effect4.Data.NatDecimal
