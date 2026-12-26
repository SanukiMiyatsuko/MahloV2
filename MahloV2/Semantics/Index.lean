import MahloV2.Semantics.Succ

/-! `Ψ` の添字を正則な項だけにしても、失うものは無いこと（意味論の側、`Classical` を使う）。

添字 `π` を任意の順序数にした崩壊を

  `Coll_π(b) = min({η < π : π ∈ C(b, η) ∧ C(b, η) ∩ π ⊆ η} ∪ {π})`

とおく（底の条件も添字の形の制限も付けない、普通の定義）。このとき `π < Λ` について

* `index_form`：`Coll_π(b) < π` となるのは、`π` が `Ω_0`・`Ω_{ζ+1}`・`Ξ_m(δ)`（`δ < b`）・`M_m` の
  どれかのときだけ。`Ψ` の値や極限の `Ω_ζ` を添字にしても、`π` のまま崩れない（`Coll_Psi`）。
* `Coll_eq_Psi`：`π` がどの `M_m` でもなければ `Coll_π(b) = Ψ_π(b)`。
* `Coll_K_eq`：`b` が正規なら `Coll_{M_m}(b) = Ψ_{Ξ_m(b)}(b+1)`。

つまり、添字を広げて得られる値は、どれも今の `Ψ` の値として書ける。 -/

namespace OCF.Mahlo

universe u

open Ordinal Rathjen

noncomputable section

variable [Setting.{u}]

/-! ### 底を下げる補題 -/

/-- `C(b, η) ∩ σ ⊆ η ≤ σ` なら、`C(b, η) ∩ C(a, σ) ⊆ C(a, η)` -/
theorem C_descend {a b η σ : Ordinal.{u}} (hησ : η ≤ σ) (hcl : ∀ x, C b η x → x < σ → x < η) :
    ∀ n x, Cn b η n x → C a σ x → C a η x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx hxa
    obtain ⟨l, hl⟩ := cnf_exists x
    refine C_of_cnf hl (fun p hp => ?_)
    have hpn := Cn_cnf hx hl p hp
    have hpa := C_cnf hxa hl hp
    have hP := hl.principal hp
    cases lt_or_le p σ with
    | inl h => exact C_lt (hcl p ⟨n, hpn⟩ h)
    | inr h =>
      have hS : ∀ y, Below b η n y → C a σ y → C a η y := fun y hy hya =>
        hy.elim (fun k hk => ih k hk.1 y hk.2 hya)
      have ga := C_gen hpa hP h
      rcases Cn_gen hpn hP (le_trans hησ h) with ⟨m, e⟩ | ⟨w, hw, hΛ, hlt, e⟩ |
          ⟨m, y, hy, _, hX, e⟩ | ⟨π, β, hπ, hβ, _, hπR, hψ, hnorm, e⟩
      · rw [e]; exact C_K _ _ m
      · rw [e] at ga ⊢
        exact C_Om hΛ (hS w hw (GenRep_Om ga hΛ hlt))
      · rw [e] at ga ⊢
        have g := GenRep_Xi ga hX
        exact C_Xi m g.2 (hS y hy g.1)
      · rw [e] at ga ⊢
        have g := GenRep_Psi ga hψ hnorm
        exact C_Psi g.2.2 hπR hψ hnorm (hS π hπ g.1) (hS β hβ g.2.1)

/-! ### 任意の順序数を添字にした崩壊 -/

/-- `C(b, η) ∩ π ⊆ η < π` で `π ∈ C(b, η)` なら `π` は加法的主数 -/
theorem index_principal {π b η : Ordinal.{u}} (hη : η < π) (hπC : C b η π)
    (hcl : ∀ x, C b η x → x < π → x < η) : IsPrincipal π := by
  obtain ⟨l, hl⟩ := cnf_exists π
  apply Classical.byContradiction
  intro hnP
  have hsmall : ∀ p, p ∈ l → p < η := by
    intro p hp
    refine hcl p (C_cnf hπC hl hp) (lt_of_le_of_ne (hl.le hp) ?_)
    intro e
    exact hnP (e ▸ hl.principal hp)
  have hsum : ∀ l' : List Ordinal.{u}, (∀ p, p ∈ l' → p < η) → ∀ q, C b η q → q < η →
      q + listSum l' < η := by
    intro l'
    induction l' with
    | nil => intro _ q _ hq; rw [listSum_nil, add_zero]; exact hq
    | cons p l' ih =>
      intro hl' q hqC hq
      have hp := hl' p List.mem_cons_self
      rw [listSum_cons, ← add_assoc]
      refine ih (fun p' hp' => hl' p' (List.mem_cons_of_mem p hp')) _ (C_add hqC (C_lt hp)) ?_
      apply lt_of_not_le
      intro hle
      obtain ⟨r, hr⟩ := exists_add_of_le q η (Or.inl hq)
      have hrη : r < η := by
        rw [hr] at hle
        refine lt_of_le_of_lt (le_of_not_lt (fun h => ?_)) hp
        exact not_lt_of_le hle ((add_lt_add_iff_right q).mpr h)
      have hC := C_add hqC (C_lt (α := b) hrη)
      rw [← hr] at hC
      exact lt_irrefl _ (hcl η hC hη)
  have h0 : (0 : Ordinal.{u}) < η := hcl 0 (C_zero _ _) (lt_of_le_of_lt (zero_le η) hη)
  have := hsum l hsmall 0 (C_zero _ _) h0
  rw [zero_add, ← hl.eq] at this
  exact lt_asymm hη this

/-- 値が `π` より小さくなる添字 `π` は、どれかの `M_m` か、今の `Ψ` の崩壊先だけ -/
theorem index_form {π b η : Ordinal.{u}} (hη : η < π) (hπC : C b η π)
    (hcl : ∀ x, C b η x → x < π → x < η) : (∃ m, 1 ≤ m ∧ π = K m) ∨ BaseA b π η := by
  have hP := index_principal hη hπC hcl
  have h0 : (0 : Ordinal.{u}) < η := hcl 0 (C_zero _ _) hP.pos
  rcases C_gen hπC hP (Or.inl hη) with ⟨m, e⟩ | ⟨w, hw, hΛ, hlt, e⟩ | ⟨m, x, hx, hxb, hX, e⟩ |
      ⟨ρ, β, hρ, _, hβb, hρR, hψ, _, e⟩
  · cases m with
    | zero => rw [e] at hη; exact absurd hη (not_lt_zero η)
    | succ m => exact Or.inl ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), e⟩
  · right
    have hwη : w < η := hcl w hw (by rw [e]; exact hlt)
    have hOm : ∀ v, v < w → Om v < η := by
      intro v hv
      have hvΛ := lt_trans _ _ _ hv hΛ
      exact hcl _ (C_Om hvΛ (C_lt (lt_trans _ _ _ hv hwη))) (by rw [e]; exact Om_lt_Om hv hΛ)
    rcases zero_or_succ_or_limit w with h | ⟨ζ, h⟩ | h
    · exact Or.inl ⟨by rw [e, h], h0⟩
    · subst h
      exact Or.inr (Or.inl ⟨ζ, hΛ, e, hOm ζ (lt_succ_self ζ)⟩)
    · have hle : Om w ≤ η := by
        rw [Om_limit h hΛ]
        exact (supLt_le_iff w Om η).mpr (fun v hv => Or.inl (hOm v hv))
      rw [← e] at hle
      exact absurd hη (not_lt_of_le hle)
  · right
    have g := xiGood_of_lt hX
    obtain ⟨n, hn⟩ := hx
    refine Or.inr (Or.inr ⟨m, x, hxb, e, by rw [e]; exact hX, ?_, ?_⟩)
    · exact hcl _ (C_K _ _ _) (by rw [e]; exact g.gt)
    · exact C_descend (Or.inl hη) hcl n x hn (by rw [e]; exact g.self)
  · -- `Ψ` の値は添字にならない
    exfalso
    have sp := Psi_spec hψ
    have hρη : η ≤ ρ := Or.inl (lt_trans _ _ _ hη (by rw [e]; exact hψ))
    have gρ := C_gen hρ hρR.1.2.isPrincipal hρη
    have hB : BaseA β ρ η := by
      rcases sp.1 with ⟨eρ, _⟩ | ⟨ζ, hζ, eρ, hlt⟩ | ⟨m, δ, hδ, eρ, hX, hK, hC⟩
      · exact Or.inl ⟨eρ, h0⟩
      · have hζΛ : ζ < Λ := lt_trans _ _ _ (lt_succ_self ζ) hζ
        have hs : succ ζ < Om (succ ζ) :=
          (Om_succ_R hζ).2.1.succ_lt (lt_of_le_of_lt (le_Om hζΛ) (Om_lt_Om (lt_succ_self ζ) hζ))
        rw [eρ] at gρ
        have hζC := C_of_succ (GenRep_Om gρ hζ hs)
        exact Or.inr (Or.inl ⟨ζ, hζ, eρ, hcl _ (C_Om hζΛ hζC) (by rw [e]; exact hlt)⟩)
      · rw [eρ] at gρ
        obtain ⟨n, hn⟩ := (GenRep_Xi gρ (by rw [← eρ]; exact hX)).1
        exact Or.inr (Or.inr ⟨m, δ, hδ, eρ, hX, hcl _ (C_K _ _ _) (by rw [e]; exact hK),
          C_descend (Or.inl hη) hcl n δ hn (by rw [e]; exact hC)⟩)
    have hle : Psi ρ β ≤ η := by
      apply Psi_le_of hB (lt_trans _ _ _ hη (by rw [e]; exact hψ))
      intro x hx hxρ
      have h1 := sp.2 x (C_mono_base (by rw [← e]; exact Or.inl hη) hx) hxρ
      exact hcl x (C_mono_arg (Or.inl hβb) hx) (by rw [e]; exact h1)
    rw [← e] at hle
    exact not_lt_of_le hle hη

/-- 添字 `π` に何の制限も付けない崩壊 -/
def Coll (π b : Ordinal.{u}) : Ordinal.{u} :=
  least (fun η => (η < π ∧ C b η π ∧ ∀ x, C b η x → x < π → x < η) ∨ η = π)

theorem Coll_le (π b : Ordinal.{u}) : Coll π b ≤ π := least_le _ (Or.inr rfl)

theorem Coll_spec {π b : Ordinal.{u}} (h : Coll π b < π) :
    C b (Coll π b) π ∧ ∀ x, C b (Coll π b) x → x < π → x < Coll π b := by
  cases (least_spec (fun η => (η < π ∧ C b η π ∧ ∀ x, C b η x → x < π → x < η) ∨ η = π)
      ⟨π, Or.inr rfl⟩).1 with
  | inl hs => exact hs.2
  | inr he => exact absurd he (ne_of_lt h)

/-- どの `M_m` でもない添字では、制限の無い崩壊は今の `Ψ` と一致する -/
theorem Coll_eq_Psi {π b : Ordinal.{u}} (hπ : ∀ m, 1 ≤ m → π ≠ K m) : Coll π b = Psi π b := by
  apply le_antisymm
  · by_cases h : Psi π b < π
    · exact least_le _ (Or.inl ⟨h, Psi_C_pi h, (Psi_spec h).2⟩)
    · rw [Psi_eq_of_not_lt h]; exact Coll_le π b
  · by_cases h : Coll π b < π
    · have sp := Coll_spec h
      rcases index_form h sp.1 sp.2 with ⟨m, hm, e⟩ | hB
      · exact absurd e (hπ m hm)
      · exact Psi_le_of hB h sp.2
    · rw [le_antisymm (Coll_le π b) (le_of_not_lt h)]; exact Psi_le π b

/-- `Ψ` の値を添字にしても崩れない -/
theorem Coll_Psi {ρ β b : Ordinal.{u}} (hψ : Psi ρ β < ρ) :
    Coll (Psi ρ β) b = Psi ρ β := by
  rw [Coll_eq_Psi (fun m _ => Psi_ne_K hψ)]
  apply Psi_eq_of_not_lt
  intro h
  exact Psi_ne_regTarget hψ (regTarget_of_Psi_lt h) rfl

/-! ### 添字が `M_m` のとき -/

/-- `Ξ_m(b)` より下で、`C(b+1, η)` は `C(b, η)` を超えない -/
theorem C_succ_descend {m : Nat} {b η : Ordinal.{u}} (hX : Xi m b < K m) (hη : η < Xi m b)
    (hb : C b η b) (hcl : ∀ x, C b η x → x < K m → x < η) :
    ∀ n x, Cn (succ b) η n x → C b (Xi m b) x → C b η x := by
  have g := xiGood_of_lt hX
  have hK : K (m - 1) < η := hcl _ (C_K _ _ _) (lt_trans _ _ _ g.gt hX)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx hxb
    obtain ⟨l, hl⟩ := cnf_exists x
    refine C_of_cnf hl (fun p hp => ?_)
    have hpn := Cn_cnf hx hl p hp
    have hpb := C_cnf hxb hl hp
    have hP := hl.principal hp
    have hS : ∀ y, Below (succ b) η n y → C b (Xi m b) y → C b η y := fun y hy hyb =>
      hy.elim (fun k hk => ih k hk.1 y hk.2 hyb)
    cases lt_or_le p η with
    | inl h => exact C_lt h
    | inr hηp =>
    have hge : Xi m b ≤ p → GenRep (C b (Xi m b)) b p := C_gen hpb hP
    rcases Cn_gen hpn hP hηp with ⟨k, e⟩ | ⟨w, hw, hΛ, hlt, e⟩ | ⟨k, y, hy, hyb, hY, e⟩ |
        ⟨π, β, hπ, hβ, hβb, hπR, hψ, hnorm, e⟩
    · rw [e]; exact C_K _ _ k
    · rw [e] at hge ⊢
      refine C_Om hΛ (hS w hw ?_)
      cases lt_or_le (Om w) (Xi m b) with
      | inl h => exact C_lt (lt_trans _ _ _ hlt h)
      | inr h => exact GenRep_Om (hge h) hΛ hlt
    · rw [e] at hge hηp ⊢
      cases lt_or_le (Xi k y) (Xi m b) with
      | inr h =>
        have gy := GenRep_Xi (hge h) hY
        exact C_Xi k gy.2 (hS y hy gy.1)
      | inl h =>
        have gy := xiGood_of_lt hY
        have hkm : k = m := by
          have h1 := K_lt_iff.mp (lt_trans _ _ _ gy.gt (lt_trans _ _ _ h hX))
          have h2 := K_lt_iff.mp (lt_of_lt_of_le hK (le_trans hηp (Or.inl hY)))
          omega
        subst hkm
        cases (Xi_lt_Xi_iff gy g).mp h with
        | inl h' => exact C_Xi k h'.1 (hS y hy h'.2)
        | inr h' => exact absurd h'.1 (not_lt_of_le (le_of_lt_succ hyb))
    · rw [e] at hge hηp ⊢
      cases lt_or_le (Psi π β) (Xi m b) with
      | inr h =>
        have gy := GenRep_Psi (hge h) hψ hnorm
        exact C_Psi gy.2.2 hπR hψ hnorm (hS π hπ gy.1) (hS β hβ gy.2.1)
      | inl h =>
        have hβb' : β ≤ b := le_of_lt_succ hβb
        have hπC : C b η π := hS π hπ (C_mono hβb' (Or.inl h) (Psi_C_pi hψ))
        have hβC : C b η β := hS β hβ (C_mono hβb' (Or.inl h) hnorm)
        cases hβb' with
        | inl hlt => exact C_Psi hlt hπR hψ hnorm hπC hβC
        | inr hβ' =>
          subst hβ'
          exfalso
          cases lt_total π (Xi m β) with
          | inl hπ' =>
            have := hcl π hπC (lt_trans _ _ _ hπ' hX)
            exact not_lt_of_le hηp (lt_trans _ _ _ hψ this)
          | inr hπ' =>
            cases hπ' with
            | inl hπ' =>
              rw [hπ', Psi_Xi_eq_of_le hX (le_refl _)] at hψ
              exact lt_irrefl _ hψ
            | inr hπ' =>
              refine (Psi_lt_target_iff hψ (Or.inr (Or.inr ⟨m, β, rfl, hX⟩)) hπ').mp h ?_
              exact (base_Xi_iff hX).mpr ⟨lt_of_lt_of_le hK hηp, hnorm⟩

/-- `M_m` を添字にした崩壊は、`Ξ_m` を通した今の `Ψ` で書ける：`Coll_{M_m}(b) = Ψ_{Ξ_m(b)}(b+1)` -/
theorem Coll_K_eq {m : Nat} (hm : 1 ≤ m) {b : Ordinal.{u}} (hb : C b (Coll (K m) b) b) :
    Coll (K m) b = Psi (Xi m b) (succ b) := by
  have hX : Xi m b < K m := Xi_lt hm (C_mono_base (Coll_le _ _) hb)
  have g := xiGood_of_lt hX
  have hψ : Psi (Xi m b) (succ b) < Xi m b := Psi_Xi_lt hX (lt_succ_self b)
  have hle : Coll (K m) b ≤ Psi (Xi m b) (succ b) := by
    refine least_le _ (Or.inl ⟨lt_trans _ _ _ hψ hX, C_K _ _ m, ?_⟩)
    intro x hx hxK
    exact (Psi_spec hψ).2 x (C_mono_arg (Or.inl (lt_succ_self b)) hx)
      (g.closed x (C_mono_base (Or.inl hψ) hx) hxK)
  have hη : Coll (K m) b < Xi m b := lt_of_le_of_lt hle hψ
  have sp := Coll_spec (lt_trans _ _ _ hη hX)
  apply le_antisymm hle
  apply Psi_le_of _ hη
  · intro x hx hxX
    obtain ⟨n, hn⟩ := hx
    exact sp.2 x (C_succ_descend hX hη hb sp.2 n x hn (C_lt hxX)) (lt_trans _ _ _ hxX hX)
  · exact Or.inr (Or.inr ⟨m, b, lt_succ_self b, rfl, hX,
      sp.2 _ (C_K _ _ _) (lt_trans _ _ _ g.gt hX), hb⟩)

end

end OCF.Mahlo
