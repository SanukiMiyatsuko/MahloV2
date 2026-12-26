import MahloV2.FS.Stk

/-! `w` から上の範囲の近似（`bel`） -/

namespace MahloOCF.FS

open Tm

variable {A : List (Tm × Tm) → Tm → Tm} {κ : Nat} {b c d g l p r u v w x y z B D π : Tm} {i j k n m : Nat}
  {E : List (Tm × Tm)} {e f : Ent} {s s' t : List Ent}

/-- `u` は `Ξ_j(B)` か `M_j`、`E` の条件はすべて `u` 未満、`A` は一段下の近似 -/
structure Cx (A : List (Tm × Tm) → Tm → Tm) (κ j : Nat) (E : List (Tm × Tm)) (u : Tm) : Prop where
  hA : ∀ {E' b}, Gd E' → (∀ e, e ∈ E' → e.1 ≠ .zero) → E' ≠ [] → WNF b → b ≠ .zero → K E' b → SpA κ E' b (A E' b)
  gd : Gd E
  ne : E ≠ []
  pos : ∀ e, e ∈ E → e.1 ≠ .zero
  lt : ∀ e, e ∈ E → Lt e.2 u
  wu : WNF u
  ku : K E u
  hj : 1 ≤ j
  sh : u = .M j ∨ ∃ B, u = .Xi j B

/-- `w` より大きい項の列は `w` の列を延ばし、その先の `Ξ` の項目の引数は `b` 未満 -/
structure Pr (j : Nat) (E : List (Tm × Tm)) (u w b : Tm) : Prop where
  w0 : w = .zero ∨ In E u w ∧ IsOF w ∧ lev w = j
  wb : WNF b
  kb : K E b
  bu : inC b b u = true
  ble : ∀ e, e ∈ E → Le b e.1
  bB : ∀ B, u = .Xi j B → Le b B
  ext : ∀ z, In E u z → nb z → lev z = j → Lt w z → ∃ s, s ≠ [] ∧ stk z = stk w ++ s ∧ ∀ f, f ∈ s → dl f ⟨2, b, none⟩
  top : ∀ f, f ∈ stk w → ¬ dl f ⟨2, b, none⟩

theorem _root_.MahloOCF.IsOF.nb (h : IsOF w) : nb w := by obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := h <;> trivial

theorem bot_lt (hO : IsOF w) (hw : WNF w) (hl : lev (.M m) ≤ lev w) : Lt (.M m) w :=
  bot_ltY rfl hl hO.principal (by obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := hO <;> rfl) hw

namespace Cx

variable (C : Cx A κ j E u)
include C

theorem lev_le (hx : WNF x) (h : Lt x u) : lev x ≤ j := by
  obtain rfl | ⟨B, rfl⟩ := C.sh
  · exact (lt_M_iffY hx C.hj).1 h
  · exact lev_le_of_lt_gen h

theorem om_lt (hx : WNF x) (h : Lt x u) : Lt (.Om x) u := by
  obtain rfl | ⟨B, rfl⟩ := C.sh
  · have := (lt_M_iffY hx C.hj).1 h
    have := C.hj
    exact lt_of_lev_lt' (by simp only [lev]; omega)
  · exact (lt_om_OFG (.inl ⟨_, _, rfl⟩) C.wu).2 h

theorem succ_lt (hx : WNF x) (h : Lt x u) : Lt (succT x) u := by
  obtain rfl | ⟨B, rfl⟩ := C.sh
  · have := (lt_M_iffY hx C.hj).1 h
    have := C.hj
    exact lt_of_lev_lt' (by cases x <;> simp only [succT, one, lev] at * <;> omega)
  · exact succT_lt_OF (.inl ⟨_, _, rfl⟩) hx C.wu h

theorem coll (hb : WNF b) (hB : ∀ B, u = .Xi j B → Le b B) (hl : WNF l) (h : lev l ≤ j) (hC : inC l b u = true) : Lt l u := by
  obtain rfl | ⟨B, rfl⟩ := C.sh
  · exact (lt_M_iffY hl C.hj).2 h
  · exact coll_xi0 C.wu l hl (mono_g hl hb C.wu.xi.2.1 hC (hB B rfl)) ((lt_M_iffY hl C.hj).2 h)

theorem xi_lt (hb : WNF b) (hB : ∀ B, u = .Xi j B → Le b B) (hy : WNF y) (h : Lt y b) (hC : inC y b u = true) :
    Lt (.Xi j y) u := by
  obtain rfl | ⟨B, rfl⟩ := C.sh
  · exact lt_of_lev_lt' (Nat.lt_succ_self _)
  · have h1 := lt_of_lt_of_leY hy hb C.wu.xi.2.1 h (hB B rfl)
    exact (lt_xi_xi0 h1.ne).2 (.inl ⟨h1, mono_g hy hb C.wu.xi.2.1 hC (hB B rfl)⟩)

theorem nb_of_gt' (hz : In E u z) (pz : isPrincipal z = true) (hw : WNF w) (hO : IsOF w) (hl : lev w = j) (h : Lt w z) :
    nb z ∧ lev z = j := by
  have h1 := C.lev_le hz.w hz.lt
  have h4 : lev z = j := by have := lev_le_of_lt_gen h; omega
  refine ⟨(nb_or_M pz).resolve_right ?_, h4⟩
  rintro ⟨m, rfl⟩
  exact Lt.asymmY hw hz.w h (bot_lt hO hw (by omega))

theorem nb_of_gt (P : Pr j E u w b) (hz : In E u z) (pz : isPrincipal z = true)
    (h : Lt (if w = .zero then kTerm (j - 1) else w) z) : nb z ∧ lev z = j ∧ Lt w z := by
  have h1 := C.lev_le hz.w hz.lt
  have h2 := C.hj
  obtain rfl | ⟨hw, hO, hl⟩ := P.w0
  · rw [ite_eq_left rfl] at h
    have h3 : z ≠ .zero := by rintro rfl; cases pz
    have h4 : lev z = j := by
      have := lev_posY hz.w h3
      have := lev_le_of_lt_gen h
      unfold kTerm at this; split at this
      · omega
      · simp only [lev] at this; omega
    refine ⟨(nb_or_M pz).resolve_right ?_, h4, zero_lt h3⟩
    rintro ⟨m, rfl⟩
    have := hz.w.M
    simp only [lev] at h4
    rw [kTerm, ite_eq_right (by omega), show j - 1 = m by omega] at h
    exact Lt.irrefl _ h
  · rw [ite_eq_right hO.ne_zero] at h
    have := C.nb_of_gt' hz pz hw.w hO hl h
    exact ⟨this.1, this.2, h⟩

/-- 条件に `(b, u)` を足した列 -/
theorem gd_cons (hb : WNF b) (hk : K E b) (hu : inC b b u = true) (hl : ∀ e, e ∈ E → Le b e.1) (hB : ∀ B, u = .Xi j B → Le b B) :
    Gd ((b, u) :: E) :=
  .cons C.gd hb C.wu hu hk C.ku (fun e he => ⟨C.lt e he, hl e he⟩)
    (.inr (C.sh.symm.imp (fun ⟨B, h⟩ => ⟨j, B, h, hB B h⟩) fun h => ⟨j, h⟩)) fun h => (C.ne h).elim

end Cx

namespace Pr

variable (C : Cx A κ j E u) (P : Pr j E u w b)
include C P

omit C in
theorem w1 : w = .zero ∨ WNF w ∧ nb w ∧ lev w = j := P.w0.imp id fun h => ⟨h.1.w, h.2.1.nb, h.2.2⟩

omit C in
theorem ww : WNF w := P.w0.elim (fun h => h ▸ WNF.zero) (·.1.w)

theorem cu : inC (cut w b) (cut w b) u = true ∧ WNF (cut w b) ∧ K E (cut w b) ∧ (∀ e, e ∈ E → Le (cut w b) e.1) ∧
    ∀ B, u = .Xi j B → Le (cut w b) B := by
  have ⟨h1, h2, _, h3⟩ := cut_spec (w := w) P.wb
  have hk := cut_K (w := w) (E := [(b, u)]) P.wb (K_cons.2 ⟨P.bu, nofun⟩)
  refine ⟨self_inC (E := []) nofun C.wu (fun v hv _ h4 _ h5 => Decidable.byContradiction fun k =>
    Nat.not_le_of_lt h5 (h3 v hv h4 k)) h1 hk (Nat.le_refl _) (Nat.le_refl _), h1, cut_K P.wb P.kb,
    fun e he => le_transY h1 P.wb (C.gd.wnf e he).1 h2 (P.ble e he),
    fun B e => le_transY h1 P.wb (by have := C.wu; subst e; exact this.xi.2.1) h2 (P.bB B e)⟩

/-- `w` より上の項の、`w` の列より先の `Ξ` の項目 -/
theorem item (hz : In E u z) (nz : nb z) (hl : lev z = j) (h : Lt w z) : ∃ s, s ≠ [] ∧ stk z = stk w ++ s ∧
    (∀ f, f ∈ s → dl f ⟨2, b, none⟩) ∧ ∀ s1 f s2, s = s1 ++ f :: s2 → f.t = 2 →
      In ((cut w b, u) :: E) (cut w b) f.d ∧ sees w f.d = true ∧ nm f.d + 1 ≤ nm z := by
  obtain ⟨s, h1, h2, h3⟩ := P.ext z hz nz hl h
  refine ⟨s, h1, h2, h3, fun s1 f s2 e ht => ?_⟩
  subst e
  rw [← List.append_assoc] at h2
  obtain ⟨y, h4, h5, h6, h7, _, h8, rfl⟩ := hz.item C.gd C.wu h2
  have h9 := two_of h4.w h5 ht
  rw [h6, hl] at h9
  have ⟨hD, _, hn, _, _, _, _, _⟩ := h9.spec h4.w
  have hs := sees_ext P.w1 h4.w h5 h9 h8
  have ⟨c1, c2, c3, c4, c5⟩ := P.cu C
  have hlt : Lt (en y).d b := (h3 _ (by simp)).elim (fun k => absurd (ht ▸ k) (Nat.lt_irrefl _)) (·.2)
  have hlt := lt_cut P.ww P.wb hD hlt hs
  refine ⟨⟨hD, hlt, K_cons.2 ⟨h9.inC h4.w C.wu c2 (inC_of_lt C.wu h4.w h4.lt) (.inr hlt), ?_⟩⟩, hs, by omega⟩
  exact h9.K h4.w C.gd.wnf h4.k fun e he => .inr (lt_of_lt_of_leY hD c2 (C.gd.wnf e he).1 hlt (c4 e he))

/-! ### `Ω` の塔 -/

theorem wv : let v := if w = .zero then kTerm (j - 1) else w
    WNF v ∧ K E v ∧ Lt v u ∧ (v = .zero ∨ isPrincipal v = true ∧ ¬ Lt v (.Om .zero)) := by
  have h2 := C.hj
  have hM {m : Nat} (h : 1 ≤ m) : ¬ Lt (.M m) (.Om .zero) := fun k => by
    have := lev_le_of_lt_gen k; simp only [lev] at this; omega
  obtain rfl | ⟨hw, hO, hl⟩ := P.w0
  · rw [ite_eq_left rfl, kTerm]
    split
    · exact ⟨.zero, K_zero, zero_lt (by obtain h | ⟨_, h⟩ := C.sh <;> rw [h] <;> nofun), .inl rfl⟩
    · refine ⟨.M' (by omega), K_M, ?_, .inr ⟨rfl, hM (by omega)⟩⟩
      obtain rfl | ⟨B, rfl⟩ := C.sh
      · exact lt_of_lev_lt' (by simp only [lev]; omega)
      · exact bot_lt (.inl ⟨_, _, rfl⟩) C.wu (by simp only [lev]; omega)
  · rw [ite_eq_right hO.ne_zero]
    exact ⟨hw.w, hw.k, hw.lt, .inr ⟨hO.principal, fun k => not_lt_zero _ ((lt_OF_omY hO hw.w .zero).1 k)⟩⟩

omit P in
theorem tow_spec {s : Tm} (hs : WNF s) (hf : omegaFixed s = false) (hl : Lt s u) (hk : K E s) : ∀ {n}, WNF (tow s n) ∧
    nm (tow s n) = nm s + n + 1 ∧ Lt s (tow s n) ∧ Lt (tow s n) u ∧ K E (tow s n) ∧ isPrincipal (tow s n) = true
  | 0 => by
    have : WNF (.Om s) := by show isNF (.Om s) = true; simp only [isNF, hf, Bool.not_false, Bool.and_true]; exact hs
    exact ⟨this, rfl, lt_om_selfY this, C.om_lt hs hl, K_om.2 hk, rfl⟩
  | n + 1 => by
    have ⟨h1, h2, h3, h4, h5, h6⟩ := tow_spec hs hf hl hk (n := n)
    have : WNF (.Om (tow s n)) := by
      show isNF (.Om (tow s n)) = true
      have : omegaFixed (tow s n) = false := by cases n <;> rfl
      simp only [isNF, this, Bool.not_false, Bool.and_true]; exact h1
    exact ⟨this, by rw [tow, nm, h2]; rfl, transY hs h1 this h3 (lt_om_selfY this), C.om_lt h1 h4, K_om.2 h5, rfl⟩

omit P in
theorem om_inv (hz : In E u z) (nz : nb z) (hO : ¬ IsOF z) (h : Le (.Om a) z) :
    ∃ ζ, In E u ζ ∧ Lt ζ z ∧ Le a ζ ∧ nm ζ + 1 ≤ nm z := by
  obtain ⟨ζ, rfl⟩ | h1 | ⟨c, x, rfl⟩ := shape_prinOF hz.w nz.prin nz.bot
  · have h2 := lt_om_selfY hz.w
    exact ⟨ζ, ⟨hz.w.om.1, transY hz.w.om.1 hz.w C.wu h2 hz.lt, K_om.1 hz.k⟩, h2, h.imp (fun h => by cases h; rfl) lt_om_iffG.1,
      Nat.le_refl _⟩
  · exact (hO h1).elim
  · have h1 := lt_om_psiOmG.1 (h.resolve_left nofun)
    have hc := hz.w.psi.piF.om.1
    have h2 : Lt c (.Psi (.Om c) x) := by
      obtain h | ⟨_, h, hs⟩ | ⟨_, _, h⟩ := hz.w.psi_shape <;> cases h
      · exact (not_lt_zero _ h1).elim
      · exact cxY hz.w hs
    refine ⟨c, ⟨hc, transY hc hz.w C.wu h2 hz.lt, fun e he => ?_⟩, h2, .inr h1, by simp only [nm]; omega⟩
    by_cases k : Lt (.Psi (.Om c) x) e.2
    · exact inC_of_lt (C.gd.wnf e he).2 hc (transY hc hz.w (C.gd.wnf e he).2 h2 k)
    · have := ((inC_psi_iff.1 (hz.k e he)).resolve_left k).1; rwa [inC_om] at this

theorem tower_spec (h0 : cut w b = .zero) (hk : nm w < k) :
    let r := tower k (if w = .zero then kTerm (j - 1) else w)
    Sp k E u (isPrincipal · = true) r ∧ isPrincipal r = true := by
  have ⟨hv, kv, vu, pv⟩ := P.wv C
  -- `v` より上の和でない項は `Ω` の不動点でなく、ノルムは `v` 以上
  have key {z : Tm} (hz : In E u z) (pz : isPrincipal z = true) (h : Lt (if w = .zero then kTerm (j - 1) else w) z) :
      nb z ∧ ¬ IsOF z ∧ nm (if w = .zero then kTerm (j - 1) else w) ≤ nm z := by
    have ⟨nz, lz, h1⟩ := C.nb_of_gt P hz pz h
    obtain ⟨s, h2, h3, h4, h5⟩ := P.item C hz nz lz h1
    refine ⟨nz, ?_, ?_⟩
    · intro hO
      obtain ⟨c, h6⟩ := stk_last nz
      rw [h3] at h6
      have hs := List.dropLast_concat_getLast h2
      rw [← hs, ← List.append_assoc] at h6
      have h7 := (List.cons.inj (List.append_inj' h6 rfl).2).1
      have := (h5 _ _ [] hs.symm (by rw [h7]; obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := hO <;> rfl)).1.lt
      rw [h0] at this
      exact not_lt_zero _ this
    · obtain hw | ⟨hw, hO, hl⟩ := P.w0
      · rw [ite_eq_left hw, kTerm]
        have := nm_pos hz.w (by rintro rfl; cases pz)
        split
        · exact Nat.zero_le _
        · exact this
      · rw [ite_eq_right hO.ne_zero]
        exact (ext_nm C.gd C.wu hz hw.w hO.nb (hl.trans lz.symm) h3).1
  have hv0 : (if w = .zero then kTerm (j - 1) else w) = .zero → nm (if w = .zero then kTerm (j - 1) else w) = 0 := fun h => by rw [h]; rfl
  generalize (if w = .zero then kTerm (j - 1) else w) = v at *
  intro r
  show Sp k E u _ (tower k v) ∧ isPrincipal (tower k v) = true
  rw [tower]
  split <;> rename_i h1
  · have pv := (pv.resolve_left fun h => by have := hv0 h; omega).1
    exact ⟨⟨⟨hv, vu, kv⟩, fun z hz pz h => have := (key hz pz h).2.2; ⟨Nat.le_trans h1 this, this⟩, .inl h1⟩, pv⟩
  have ⟨s, hs⟩ : ∃ s : Tm, s = if v = .zero then .zero else .plus v one := ⟨_, rfl⟩
  simp only [← hs]
  -- 塔の底 `s` は `0` か `v + 1`
  have ⟨ws, ks, su, fs, vs, hsz⟩ : WNF s ∧ K E s ∧ Lt s u ∧ omegaFixed s = false ∧ Le v s ∧
      ∀ ζ, In E u ζ → Le s ζ → nm s ≤ nm ζ := by
    obtain h0 | ⟨pv, hv'⟩ := pv
    · rw [ite_eq_left h0] at hs
      subst hs h0
      exact ⟨.zero, K_zero, vu, rfl, .inl rfl, fun _ _ _ => Nat.zero_le _⟩
    · have v0 : v ≠ .zero := by rintro rfl; cases pv
      have e : s = succT v := by rw [hs, ite_eq_right v0]; cases v <;> first | rfl | cases pv
      have hK : K E s := by rw [hs, ite_eq_right v0]; exact K_plus.2 ⟨kv, fun e he =>
        inC_psi_iff.2 (.inr ⟨by rw [inC_om]; exact inC_zero _ _, inC_zero _ _, zero_lt (C.pos e he)⟩)⟩
      rw [e] at hK ⊢
      refine ⟨succT_WNF hv, hK, C.succ_lt hv vu, omegaFixed_succT v, .inr (lt_succT v), fun ζ hζ h => ?_⟩
      have hn : nm (succT v) = max (nm v) 2 := by cases v <;> first | rfl | cases pv
      have h2 : Lt v ζ := h.elim (· ▸ lt_succT v) (transY hv (succT_WNF hv) hζ.w (lt_succT v))
      have p0 := prin_hd hζ.w fun h => by rw [h] at h2; exact not_lt_zero _ h2
      have hh : Le v (hd ζ) := le_of_not_ltY (wnf_hd hζ.w) hv fun k => Lt.asymmY hv hζ.w h2 ((hd_lt' hζ.w pv).1 k)
      have hz : In E u (hd ζ) := ⟨wnf_hd hζ.w, lt_of_le_of_ltY (wnf_hd hζ.w) hζ.w C.wu (hd_le hζ.w) hζ.lt, K_hd hζ.k⟩
      rw [hn]
      have hle := nm_hd (x := ζ)
      obtain hh | hh := hh
      · cases ζ with
        | plus a b =>
          have := nm_pos hζ.w.plus.2.1 hζ.w.plus.2.2.2
          rw [hh]
          simp only [hd, nm]; omega
        | _ => exact (Lt.irrefl _ (hh ▸ h2)).elim
      · have ⟨n1, n2, n3⟩ := key hz p0 hh
        obtain ⟨a, e⟩ | e | ⟨c, a, e⟩ := shape_prinOF hz.w p0 n1.bot
        · have h3 : a ≠ .zero := by rintro rfl; exact hv' (e ▸ hh)
          have := nm_pos (e ▸ hz.w).om.1 h3
          rw [e] at hle n3; simp only [nm] at hle n3; omega
        · exact (n2 e).elim
        · have h4 : WNF (.Psi (.Om c) a) := e ▸ hz.w
          have h3 : c ≠ .zero := by rintro rfl; exact hv' (transY hv h4 .om_zero (e ▸ hh) (lt_psi_targetY h4))
          have := nm_pos h4.psi.piF.om.1 h3
          rw [e] at hle n3; simp only [nm] at hle n3; omega
  have ⟨t1, t2, t3, t4, t5, t6⟩ := tow_spec C ws fs su ks (n := k - 1 - nm s)
  have vt := lt_of_le_of_ltY hv ws t1 vs t3
  have low : ∀ n z, In E u z → isPrincipal z = true → Lt v z → Le (tow s n) z → nm s + n + 1 ≤ nm z := by
    intro n
    induction n with
    | zero =>
      intro z hz pz h h'
      have ⟨n1, n2, _⟩ := key hz pz h
      obtain ⟨ζ, h1, _, h2, h3⟩ := om_inv C hz n1 n2 h'
      have := hsz ζ h1 h2; omega
    | succ n ih =>
      intro z hz pz h h'
      have ⟨n1, n2, _⟩ := key hz pz h
      have ⟨t1, t2, t3, t4, t5, t6⟩ := tow_spec C ws fs su ks (n := n)
      obtain ⟨ζ, h1, _, h2, h3⟩ := om_inv C hz n1 n2 h'
      have hζ0 : ζ ≠ .zero := by
        rintro rfl; exact h2.elim (fun h => by rw [h] at t6; cases t6) (not_lt_zero _)
      have h4 : Le (tow s n) (hd ζ) := le_of_not_ltY (wnf_hd h1.w) t1 fun k => not_lt_of_leY t1 h1.w h2 ((hd_lt' h1.w t6).1 k)
      have := ih (hd ζ) ⟨wnf_hd h1.w, lt_of_le_of_ltY (wnf_hd h1.w) h1.w C.wu (hd_le h1.w) h1.lt, K_hd h1.k⟩ (prin_hd h1.w hζ0)
        (lt_of_lt_of_leY hv t1 (wnf_hd h1.w) (lt_of_le_of_ltY hv ws t1 vs t3) h4) h4
      have := nm_hd (x := ζ)
      omega
  refine ⟨⟨⟨t1, t4, t5⟩, fun z hz pz h => ?_, .inl (by rw [t2]; omega)⟩, t6⟩
  have := low _ z hz pz (transY hv t1 hz.w vt h) (.inr h)
  rw [t2]; exact ⟨by omega, by omega⟩

/-! ### `Ξ_j(y)` -/

/-- `w` が見える `cut w b` 未満の項の近似 -/
theorem pick (h0 : cut w b ≠ .zero) :
    let y := A ((cut w b, u) :: E) (cut w b)
    let y := if sees w y then y else ad w y
    Sp κ ((cut w b, u) :: E) (cut w b) (sees w · = true) y ∧ sees w y = true ∧ inC y y u = true ∧ nm w ≤ nm y := by
  have ⟨c1, c2, c3, c4, c5⟩ := P.cu C
  have hG := C.gd_cons c2 c3 c1 c4 c5
  have hK : K ((cut w b, u) :: E) (cut w b) := K_cons.2 ⟨c1, c3⟩
  have S := C.hA hG (List.forall_mem_cons.2 ⟨h0, C.pos⟩) nofun c2 h0 hK
  have hH : w ≠ .zero → Hw ((cut w b, u) :: E) w := fun hw0 l hl hk pl ll h => by
    have ⟨hw, hO, lw⟩ := P.w0.resolve_left hw0
    have hz : In E u l := ⟨hl, C.coll c2 c5 hl (Nat.le_of_eq (ll.trans lw)) (K_cons.1 hk).1, (K_cons.1 hk).2⟩
    obtain rfl | h := le_of_not_ltY hl hw.w h
    · exact Nat.le_refl _
    have nl : nb l := (nb_or_M pl).resolve_right fun ⟨m, e⟩ => by
      subst e; exact Lt.asymmY hw.w hl h (bot_lt hO hw.w (Nat.le_of_eq ll))
    obtain ⟨s, _, h2, _⟩ := P.ext l hz nl (ll.trans lw) h
    exact (ext_nm C.gd C.wu hz hw.w hO.nb ll.symm h2).1
  intro y y'
  replace S : SpA κ ((cut w b, u) :: E) (cut w b) y := S
  -- `y ∈ C(y, u)`
  have hy : inC y y u = true := self_inC (fun e he => ⟨(C.gd.wnf e he).2, C.lt e he⟩) C.wu (fun v hv h1 h2 h3 h4 =>
    Decidable.byContradiction fun k => by
      obtain rfl | k := le_of_not_ltY hv S.mem.w k
      · exact Nat.lt_irrefl _ h4
      · exact Nat.not_le_of_lt h3 (S.up v ⟨hv, h2, h1⟩ trivial k).2) S.mem.w S.mem.k (Nat.le_refl _) (Nat.le_refl _)
  have hn (hw0 : w ≠ .zero) {D : Tm} (hD : In ((cut w b, u) :: E) (cut w b) D) (hs : sees w D = true) : nm w ≤ nm D := by
    have ⟨hw, hO, lw⟩ := P.w0.resolve_left hw0
    exact (sees_nm hG hw.w hO (hH hw0) hD.w hD.k hs).1
  have hn' {D : Tm} (hD : In ((cut w b, u) :: E) (cut w b) D) (hs : sees w D = true) : nm w ≤ nm D := by
    by_cases hw0 : w = .zero
    · subst hw0; exact Nat.zero_le _
    · exact hn hw0 hD hs
  by_cases hs : sees w y = true
  · have e : y' = y := ite_eq_left hs
    rw [e]
    exact ⟨⟨S.mem, fun z hz _ => S.up z hz trivial, S.big.imp id fun h z hz _ => h z hz trivial⟩, hs, hy, hn' S.mem hs⟩
  · have e : y' = ad w y := ite_eq_right hs
    have hw0 : w ≠ .zero := by intro h; exact hs (h ▸ sees_zero)
    have ⟨hw, hO, lw⟩ := P.w0.resolve_left hw0
    have hs' : sees w y = false := (Bool.not_eq_true _).mp hs
    have ⟨a1, a2⟩ := S.ad w hw.w hO (hH hw0) (cut_okc P.wb h0) hs'
    have ⟨b1, b2, _⟩ := ad_spec hw.w hO.principal S.mem.w
    have hsy := ad_sees hw.w hO S.mem.w
    have h2 : Lt y (ad w y) := b2.resolve_left fun k => hs (by rw [k]; exact hsy)
    have hm : In ((cut w b, u) :: E) (cut w b) (ad w y) := ⟨b1, a1, fun e he => ad_inC (S.mem.k e he) (by
      obtain rfl | he := List.mem_cons.1 he
      · exact inC_of_lt C.wu hw.w hw.lt
      · exact hw.k e he)⟩
    rw [e]
    refine ⟨⟨hm, fun z hz hs h => ⟨(S.up z hz trivial (transY S.mem.w b1 hz.w h2 h)).1, a2 z hz hs h⟩, .inl (S.up _ hm trivial h2).1⟩,
      hsy, ad_inC (mono_g S.mem.w S.mem.w b1 hy (.inr h2)) (inC_of_lt C.wu hw.w hw.lt), hn' hm hsy⟩

/-- `q = Ξ_j(y)` の列と、`q` より上の項 -/
theorem step (S : Sp κ ((cut w b, u) :: E) (cut w b) (sees w · = true) y) (hs : sees w y = true) (hy : inC y y u = true) :
    In E u (.Xi j y) ∧ (∀ z, In E u z → nb z → lev z = j → Lt (.Xi j y) z → (κ ≤ nm y ∧ κ + 1 ≤ nm z ∧ nm y + 1 ≤ nm z) ∨
      ∃ s, s ≠ [] ∧ stk z = stk (.Xi j y) ++ s) ∧ (nm y < κ → Pr j E u (.Xi j y) y) := by
  have ⟨c1, c2, c3, c4, c5⟩ := P.cu C
  have ⟨c6, c7, _, _⟩ := cut_spec (w := w) P.wb
  have ⟨wy, yb, ky⟩ := S.mem
  have ky' := (K_cons.1 ky).2
  have hyb : Lt y b := lt_of_lt_of_leY wy c2 P.wb yb c7
  have hq : WNF (.Xi j y) := by
    have : inC y y (.M j) = true := inC_mono y y u y (.M j) hy (fun v hv k =>
      (lt_M_iffY (wy.of_mem_subs hv) C.hj).2 (C.lev_le (wy.of_mem_subs hv) k)) fun _ _ k => k
    show isNF (.Xi j y) = true
    simp only [isNF, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨C.hj, wy⟩, this⟩
  have hqu : Lt (.Xi j y) u := C.xi_lt c2 c5 wy yb (K_cons.1 ky).1
  have hIn : In E u (.Xi j y) := ⟨hq, hqu, K_xi ky' fun e he => lt_of_lt_of_leY wy c2 (C.gd.wnf e he).1 yb (c4 e he)⟩
  have hd : dl ⟨2, y, none⟩ ⟨2, b, none⟩ := .inr ⟨rfl, hyb⟩
  have ht : ∀ f, f ∈ stk w → WNF f.d := fun f hf => (stk_eW (P.ww) hf).1
  -- `w` の先の項目は `Ξ_j(y)` の項目より小さいか、大きな引数を持つ
  have big {z : Tm} (hz : In E u z) {f : Ent} (hf : f.t = 2 → In ((cut w b, u) :: E) (cut w b) f.d ∧ sees w f.d = true ∧ nm f.d + 1 ≤ nm z)
      (hb : dl f ⟨2, b, none⟩) (h : dl ⟨2, y, none⟩ f) : κ ≤ nm y ∧ κ + 1 ≤ nm z ∧ nm y + 1 ≤ nm z := by
    have h2 : f.t = 2 ∧ Lt y f.d := by
      obtain h | ⟨h, h'⟩ := h
      · obtain k | ⟨k, _⟩ := hb
        · exact absurd (Nat.lt_trans h k) (Nat.lt_irrefl _)
        · rw [k] at h; exact absurd h (Nat.lt_irrefl _)
      · exact ⟨h.symm, h'⟩
    have ⟨h3, h4, h5⟩ := hf h2.1
    have := S.up _ h3 h4 h2.2
    exact ⟨S.big.resolve_right fun h => h _ h3 h4 h2.2, by omega, by omega⟩
  -- `Ξ_j(y)` の列は、`w` の列に項目を一つ足したもの
  have hst : stk (.Xi j y) = stk w ++ [⟨2, y, none⟩] := by
    rw [stk_nb (x := .Xi j y) trivial]
    have : ∃ s, stk (par (.Xi j y)) = stk w ++ s ∧ put ⟨2, y, none⟩ s = [⟨2, y, none⟩] := by
      by_cases h0 : par (.Xi j y) = .zero
      · have : w = .zero := by
          refine Decidable.byContradiction fun hw0 => ?_
          have ⟨hw, hO, lw⟩ := P.w0.resolve_left hw0
          simp only [sees, lw, h0, Bool.not_eq_true', decide_eq_false_iff_not] at hs
          exact hs (zero_lt hw0)
        rw [h0, this, stk_zero]; exact ⟨[], rfl, rfl⟩
      · have hp := (par_spec hq trivial).resolve_left h0
        have hpI := hIn.par C.gd C.wu trivial h0
        have hw : Le w (par (.Xi j y)) := by
          obtain rfl | ⟨hw, hO, lw⟩ := P.w0
          · exact .inr (zero_lt h0)
          · simp only [sees, lw, Bool.not_eq_true', decide_eq_false_iff_not] at hs
            exact le_of_not_ltY hp.1 hw.w hs
        obtain rfl | hw := hw
        · exact ⟨[], (List.append_nil _).symm, rfl⟩
        have np : nb (par (.Xi j y)) := (nb_or_M hp.2.1).resolve_right fun ⟨m, e⟩ => by
          obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := fr_node (mem_par h0).1 <;> rw [e] at h <;> cases h
        obtain ⟨s, h1, h2, h3, h4⟩ := P.item C hpI np hp.2.2.1 hw
        obtain _ | ⟨f, s⟩ := s
        · exact (h1 rfl).elim
        refine ⟨_, h2, ?_⟩
        rw [put, ite_eq_right]
        intro k
        have h5 := h4 [] f s rfl
        have := (big (z := par (.Xi j y)) hpI h5 (h3 f List.mem_cons_self) k).2.2
        have : nm (par (.Xi j y)) ≤ nm y := mx_mem.elim (fun h => by rw [show par (.Xi j y) = .zero from h]; exact Nat.zero_le _)
          fun h => nm_subs (fr_spec h.1).1
        omega
    obtain ⟨s, h1, h2⟩ := this
    rw [h1, show en (.Xi j y) = ⟨2, y, none⟩ from rfl, put_ge P.top ht wy P.wb hd, h2]
  have hwq : Lt w (.Xi j y) := by
    obtain rfl | ⟨hw, hO, lw⟩ := P.w0
    · exact zero_lt nofun
    · refine lt_of_stk hw.w hq hO.principal rfl lw ?_
      rw [hst]
      have := LLt_app_left (s := stk w) (t := []) (q := [⟨2, y, none⟩]) trivial
      rwa [List.append_nil] at this
  have hz' (z : Tm) (hz : In E u z) (nz : nb z) (lz : lev z = j) (h : Lt (.Xi j y) z) : (κ ≤ nm y ∧ κ + 1 ≤ nm z ∧ nm y + 1 ≤ nm z) ∨
      ∃ s, s ≠ [] ∧ stk z = stk (.Xi j y) ++ s := by
    obtain ⟨s, h1, h2, h3, h4⟩ := P.item C hz nz lz (transY P.ww hq hz.w hwq h)
    obtain _ | ⟨f, s⟩ := s
    · exact (h1 rfl).elim
    have h5 := stk_lt hq hz.w rfl nz.prin lz.symm h
    rw [hst, h2] at h5
    obtain h5 | ⟨rfl, h6⟩ := LLt_app' h5
    · obtain h5 | ⟨_, _, h5⟩ := h5
      · exact .inl (big hz (h4 [] f s rfl) (h3 f List.mem_cons_self) h5)
      · exact h5.elim
    · exact .inr ⟨s, fun h => by rw [h] at h6; exact h6, by rw [h2, hst, List.append_assoc]; rfl⟩
  refine ⟨hIn, hz', fun hk => ⟨.inr ⟨hIn, .inl ⟨_, _, rfl⟩, rfl⟩, wy, ky', hy, fun e he => ?_, fun B e => ?_, fun z hz nz lz h => ?_, ?_⟩⟩
  · exact .inr (lt_of_lt_of_leY wy c2 (C.gd.wnf e he).1 yb (c4 e he))
  · exact .inr (lt_of_lt_of_leY wy c2 (by have := C.wu; subst e; exact this.xi.2.1) yb (c5 B e))
  · obtain h1 | ⟨s, h1, h2⟩ := hz' z hz nz lz h
    · exact absurd h1.1 (Nat.not_le_of_lt hk)
    · exact ⟨s, h1, h2, fun f hf => sorted_app h2 (by rw [hst]; simp) hf⟩
  · rw [hst]
    intro f hf k
    obtain hf | hf := List.mem_append.1 hf
    · exact P.top f hf (k.trans hd (ht f hf) wy P.wb)
    · rw [List.mem_singleton.1 hf] at k
      exact k.elim (Nat.lt_irrefl _) fun k => Lt.irrefl _ k.2

omit P in
theorem ret {w b : Tm} (P : Pr j E u w b) (h : k ≤ nm w) (h0 : w ≠ .zero) : Sp k E u (isPrincipal · = true) w ∧ isPrincipal w = true := by
  have ⟨hw, hO, lw⟩ := P.w0.resolve_left h0
  refine ⟨⟨hw, fun z hz pz k1 => ?_, .inl h⟩, hO.principal⟩
  have ⟨nz, lz, _⟩ := C.nb_of_gt P hz pz (by rwa [ite_eq_right h0])
  obtain ⟨s, _, h2, _⟩ := P.ext z hz nz lz k1
  have := (ext_nm C.gd C.wu hz hw.w hO.nb (lw.trans lz.symm) h2).1
  exact ⟨Nat.le_trans h this, this⟩

omit P in
/-- `bel` の仕様 -/
theorem spec : ∀ {n w b}, Pr j E u w b → κ + 1 ≤ nm w + n → (w = .zero → n ≠ 0) →
    Sp (κ + 1) E u (isPrincipal · = true) (bel A (κ + 1) j E u n w b) ∧ isPrincipal (bel A (κ + 1) j E u n w b) = true := by
  intro n
  induction n with
  | zero =>
    intro w b P h h0
    exact ret C P h fun h => h0 h rfl
  | succ n ih =>
    intro w b P h _
    rw [bel]
    by_cases k1 : κ + 1 ≤ nm w
    · rw [ite_eq_left k1]
      exact ret C P k1 fun h => by subst h; exact Nat.not_succ_le_zero _ k1
    rw [ite_eq_right k1]
    by_cases k2 : cut w b = .zero
    · rw [ite_eq_left k2]
      exact P.tower_spec C k2 (Nat.lt_of_not_le k1)
    rw [ite_eq_right k2]
    have ⟨S, hs, hy, hn⟩ := P.pick C k2
    simp only at S hs hy hn ⊢
    generalize (if sees w (A ((cut w b, u) :: E) (cut w b)) = true then A ((cut w b, u) :: E) (cut w b) else
      ad w (A ((cut w b, u) :: E) (cut w b))) = y at *
    have ⟨h1, h2, h3⟩ := P.step C S hs hy
    by_cases k3 : κ ≤ nm y
    · have : bel A (κ + 1) j E u n (.Xi j y) y = .Xi j y := by
        cases n with
        | zero => rfl
        | succ n => rw [bel, ite_eq_left (show κ + 1 ≤ nm (.Xi j y) from Nat.succ_le_succ k3)]
      rw [this]
      refine ⟨⟨h1, fun z hz pz h => ?_, .inl (Nat.succ_le_succ k3)⟩, rfl⟩
      have ⟨nz, lz⟩ := C.nb_of_gt' hz pz h1.w (.inl ⟨_, _, rfl⟩) rfl h
      obtain h4 | ⟨s, _, h4⟩ := h2 z hz nz lz h
      · exact h4.2
      · have := (ext_nm C.gd C.wu hz h1.w trivial lz.symm h4).1
        exact ⟨Nat.le_trans (Nat.succ_le_succ k3) this, this⟩
    · exact ih (h3 (Nat.lt_of_not_le k3)) (by simp only [nm]; omega) nofun

end Pr

end MahloOCF.FS
