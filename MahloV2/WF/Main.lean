import MahloV2.WF.Fund

/-! 記法系だけで述べた主定理。大基数の仮定も `Classical.choice` も使わない（公理は `propext`・`Quot.sound`
だけ。末尾の `#guard_msgs` で検査）。意味論（`MahloV2/Semantics`）は読み込まない。 -/

namespace MahloOCF

/-- 標準形の項の型 -/
abbrev NF : Type := {t : Tm // isNF t = true}

/-- 標準形の上の順序 -/
def NFLt (a b : NF) : Prop := lt a.1 b.1 = true

theorem lt_iff_Lt {a b : Tm} : lt a b = true ↔ Lt a b := by
  unfold lt Lt
  simp only [beq_iff_eq]

theorem nfLt_iff {a b : NF} : NFLt a b ↔ Lt a.1 b.1 := lt_iff_Lt

/-- 主定理：標準形の上の `<` は整礎 -/
theorem wellFounded_NFLt : WellFounded NFLt :=
  Subrelation.wf (fun h => nfLt_iff.mp h) wellFounded_isNF

/-- 標準形の上の `<` は狭義全順序 -/
theorem lt_strictTotal_NF :
    (∀ a : NF, ¬ NFLt a a) ∧ (∀ a b c : NF, NFLt a b → NFLt b c → NFLt a c) ∧
      (∀ a b : NF, NFLt a b ∨ a = b ∨ NFLt b a) := by
  refine ⟨fun a h => Lt.irrefl _ (nfLt_iff.mp h), fun a b c h1 h2 =>
    nfLt_iff.mpr (transY a.2 b.2 c.2 (nfLt_iff.mp h1) (nfLt_iff.mp h2)), fun a b => ?_⟩
  rcases triY a.2 b.2 with h | h | h
  · exact Or.inl (nfLt_iff.mpr h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (nfLt_iff.mpr h))

/-- 標準形の上で `cmp` が `.eq` ⟺ 等しい -/
theorem cmp_eq_iff_NF (a b : NF) : cmp a.1 b.1 = .eq ↔ a = b :=
  ⟨fun e => Subtype.ext (eqY a.2 b.2 e), fun e => by rw [e]; exact cmp_self _⟩

/-- 標準形の上で `cmp` は反対称 -/
theorem cmp_swap_NF (a b : NF) : cmp b.1 a.1 = (cmp a.1 b.1).swap := swapY a.2 b.2

/-- 記法系の基本列：`Ψ_π(b+1)` が標準形で
    `π = Ω_0` か `Ω_{c'+1}` なら、`Ψ_π(b)·(n+1)`（`fsTerm`）は標準形で狭義増加し、`Ψ_π(b+1)` 未満で、
    `Ψ_π(b+1)` 未満の標準形はどれかの `Ψ_π(b)·(n+1)` 未満 -/
theorem fs_psi_succ_NF {pi c : Tm} (h : isNF (.Psi pi c) = true)
    (hpi : pi = .Om .zero ∨ ∃ c', pi = .Om c' ∧ isSucc c' = true) (hc : isSucc c = true) :
    isNF (.Psi pi (predT c)) = true ∧
      (∀ n, isNF (fsTerm pi (predT c) n) = true) ∧
      (∀ n, lt (fsTerm pi (predT c) n) (fsTerm pi (predT c) (n + 1)) = true) ∧
      (∀ n, lt (fsTerm pi (predT c) n) (.Psi pi c) = true) ∧
      (∀ x, isNF x = true → lt x (.Psi pi c) = true →
        ∃ n, lt x (fsTerm pi (predT c) n) = true) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fs_psi_succY h hpi hc
  exact ⟨h1, h2, fun n => lt_iff_Lt.mpr (h3 n), fun n => lt_iff_Lt.mpr (h4 n),
    fun x hx hxt => (h5 x hx (lt_iff_Lt.mp hxt)).imp (fun _ hn => lt_iff_Lt.mpr hn)⟩

end MahloOCF

/-- info: 'MahloOCF.wellFounded_NFLt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.wellFounded_NFLt

/-- info: 'MahloOCF.lt_strictTotal_NF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.lt_strictTotal_NF

/-- info: 'MahloOCF.cmp_eq_iff_NF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.cmp_eq_iff_NF

/-- info: 'MahloOCF.fs_psi_succ_NF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.fs_psi_succ_NF
