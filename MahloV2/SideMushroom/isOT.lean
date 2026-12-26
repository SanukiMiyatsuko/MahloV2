import MahloV2.SideMushroom.isNF

/-! `isOT`・`isSubOT` の定義と、`isOT x ↔ isNF x ∧ x < P 0 (P 1 Z Z) Z`、`isNF x ↔ isSubOT x`。
そこから、`isOT` の上での基本列の共終性、`isSubOT` の上での `<` と `fundStep` の整礎性と、
`<` と `fundStep` の推移閉包の同値、`isSubOT` の有限の判定。 -/

namespace SideMushroom

open T

inductive isOT : T → Prop where
| base (n : Nat) : isOT (P 0 (P 0 (P n Z Z) Z) Z)
| step (s t : T) (h : isOT s) : isOT (fund s t)

inductive isSubT : T → T → Prop where
| refl (x : T) : isSubT x x
| arg {x a b c} (h : isSubT x b) : isSubT x (P a b c)
| tail {x a b c} (h : isSubT x c) : isSubT x (P a b c)

def isSubOT (s : T) : Prop := ∃ y, isOT y ∧ isSubT s y

theorem isNF_base {n} (hx : isNF x) (h : top x ≤ n) : isNF (P 0 (P 0 (P n x Z) Z) Z) :=
  have h := pad hx h
  ⟨h.1, trivial, trivial, fun _ hl => triv (.inl hl), h.2 _⟩

theorem isOT.nf {s : T} (h : isOT s) : isNF s ∧ s < P 0 (M 0) Z := by
  induction h with
  | base n => exact ⟨isNF_base trivial (Nat.zero_le n), .inr ⟨rfl, .inl (.inl Nat.zero_lt_one)⟩⟩
  | step s t _ ih =>
    have h := ((fund_spec ih.1).2 ih.2).1 t
    exact ⟨h.1, le_lt h.2 ih.2⟩

theorem fund_cofinal (s x : T) (hs : isOT s) (hx : isOT x) (h : x < s) : ∃ t, Dm s t ∧ x ≤ fund s t :=
  ((fund_spec hs.nf.1).2 hs.nf.2).2 x hx.nf.1 h

theorem isOT_iff (x : T) : isOT x ↔ isNF x ∧ x < P 0 (P 1 Z Z) Z := by
  refine ⟨isOT.nf, fun ⟨hx, h⟩ => ?_⟩
  suffices H : ∀ s, isOT s → x ≤ s → isOT x from match x, h with
    | Z, _ => H _ (.base 0) (Z_le _)
    | P 0 Z _, _ => H _ (.base 0) (.inl (lt_P1 trivial))
    | P 0 (P 0 u _) _, _ => H _ (.base (top u)) (.inl (lt_P1 (lt_P1 (top_lt .refl))))
    | P (_ + 1) _ _, h => nomatch idx_le (.inl h)
    | P 0 (P (_ + 1) _ _) _, h => nomatch P_M.1 (lt_P1' h)
  intro s
  induction s using nf_wf.induction with
  | h s ih =>
    rintro hs (h | rfl)
    · have ⟨h1, h2⟩ := fund_spec hs.nf.1
      have ⟨t, ht, h3⟩ := (h2 hs.nf.2).2 x hx h
      have hs := hs.step _ t
      exact ih _ ⟨hs.nf.1, h1 t ht⟩ hs h3
    · exact hs

theorem isSubT.nf : ∀ {x y}, isSubT x y → isNF y → isNF x
| _, _, .refl _, h => h
| _, _, .arg k, h => k.nf h.1
| _, _, .tail k, h => k.nf h.2.1

theorem isNF_iff_isSubOT (x : T) : isNF x ↔ isSubOT x := by
  constructor
  · exact fun h => ⟨_, (isOT_iff _).2 ⟨isNF_base h .refl,
      .inr ⟨rfl, .inl (.inl Nat.zero_lt_one)⟩⟩, .arg (.arg (.arg (.refl x)))⟩
  · exact fun ⟨y, hy, h⟩ => h.nf hy.nf.1

def SubOT := {s : T // isSubOT s}

namespace SubOT

instance : LT SubOT := ⟨fun x y => x.1 < y.1⟩

theorem nf (x : SubOT) : isNF x.1 := (isNF_iff_isSubOT _).2 x.2

theorem wellFounded : WellFounded fun a b : SubOT => a < b :=
  Subrelation.wf (fun {x _} h => ⟨x.nf, h⟩) (InvImage.wf (·.1) nf_wf)

instance : WellFoundedRelation SubOT := ⟨(· < ·), wellFounded⟩

def fundStep (x y : SubOT) : Prop := ∃ t, Dm y.1 t ∧ x.1 = fund y.1 t

theorem fundStep_lt {x y : SubOT} : fundStep x y → x < y := fun ⟨_, h, e⟩ =>
  show x.1 < y.1 from e ▸ (fund_spec y.nf).1 _ h

theorem fundStep_wellFounded : WellFounded fundStep := Subrelation.wf fundStep_lt wellFounded

theorem lt_iff_transGen {a b : SubOT} : b < a ↔ Relation.TransGen fundStep b a := by
  constructor <;> intro h
  · induction a using fundStep_wellFounded.induction with
    | h a ih =>
      have ⟨t, h1, h2, h3⟩ := exists_fundStep a.nf b.nf h
      have ha : fundStep ⟨_, (isNF_iff_isSubOT _).1 h2⟩ a := ⟨t, h1, rfl⟩
      exact h3.elim (fun h => (ih _ ha h).tail ha) fun h => .single ((Subtype.ext h : b = ⟨_, _⟩) ▸ ha)
  · induction h with
    | single h => exact fundStep_lt h
    | tail _ h ih => exact T.trans ih (fundStep_lt h)

end SubOT

instance (x : T) : Decidable (isSubOT x) := decidable_of_iff _ (isNF_iff_isSubOT x)
instance (x : T) : Decidable (isOT x) := decidable_of_iff _ (isOT_iff x).symm

theorem isNF.check_iff_isSubOT (x : T) : isNF.check x = true ↔ isSubOT x :=
  decide_eq_true_iff.trans (isNF_iff_isSubOT x)

example : isSubOT (P 1 Z Z) ∧ ¬ isOT (P 1 Z Z) := by decide
example : isNF (P 1 (P 2 Z Z) Z) ∧ ¬ isNF (P 0 (P 1 (P 2 Z Z) Z) Z) := by decide

#print axioms fund_cofinal
#print axioms SubOT.wellFounded
#print axioms SubOT.fundStep_wellFounded
#print axioms SubOT.lt_iff_transGen
#print axioms isNF_iff_isSubOT
#print axioms isNF.check_iff_isSubOT

end SideMushroom
