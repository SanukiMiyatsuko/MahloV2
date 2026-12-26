import MahloV2.FS.Low

/-! `Ξ_j(B)` の下の近似 -/

namespace MahloOCF.FS

open Tm

variable {A : List (Tm × Tm) → Tm → Tm} {κ : Nat} {a b c d g l p r u v w x y z B D π ζ : Tm} {i j k n m N : Nat} {E E' : List (Tm × Tm)}
  {e f : Ent} {s s' t : List Ent}

theorem LLt.trs {p q : Tm} {s : List Ent} (hp : WNF p) (hq : WNF q) (hs : ∀ e, e ∈ s → eW e) (h : LLt (stk p) (stk q)) (h' : LLt (stk q) s) :
    LLt (stk p) s :=
  LLt.trans' (fun _ _ _ he hf hg h h' => h.trans h' (stk_eW hp he) (stk_eW hq hf) (hs _ hg)) h h'

/-- `s` と `s ++ [e]` の間の列 -/
theorem between : ∀ {s t : List Ent}, (∀ f, f ∈ s → eW f) → (∀ f, f ∈ t → eW f) → LLt s t → LLt t (s ++ [e]) →
    ∃ f r, t = s ++ f :: r ∧ eLt f e
  | [], [], _, _, h, _ => h.elim
  | [], f :: r, _, _, _, h => ⟨f, r, rfl, h.resolve_right fun h => LLt_nil h.2⟩
  | _ :: _, [], _, _, h, _ => h.elim
  | g :: s, h :: t, hs, ht, h1, h2 => by
    have wg := hs g List.mem_cons_self
    have wh := ht h List.mem_cons_self
    obtain h1 | ⟨rfl, h1⟩ := h1
    · obtain h2 | ⟨rfl, _⟩ := h2
      · exact (eLt_irrefl (h1.trans h2 wg wh wg)).elim
      · exact (eLt_irrefl h1).elim
    · obtain h2 | ⟨_, h2⟩ := h2
      · exact (eLt_irrefl h2).elim
      · obtain ⟨f, r, rfl, h3⟩ := between (fun f hf => hs f (List.mem_cons_of_mem _ hf)) (fun f hf => ht f (List.mem_cons_of_mem _ hf)) h1 h2
        exact ⟨f, r, rfl, h3⟩

theorem put_app : ∀ {s t : List Ent}, (∀ f, f ∈ s → dl e f) → put e (s ++ t) = s ++ put e t
  | [], _, _ => rfl
  | f :: s, t, h => by
    rw [List.cons_append, put, ite_eq_left (h f List.mem_cons_self), put_app fun f hf => h f (List.mem_cons_of_mem _ hf)]; rfl

/-- `Ξ_j(B)` の列の、最後の項目より前の部分を与える項 -/
def bs (j : Nat) (B : Tm) : Tm := up (ge j B) (par (.Xi j B))

theorem par_xi (hu : WNF (.Xi j B)) : WNF (par (.Xi j B)) ∧ (nb (par (.Xi j B)) → lev (par (.Xi j B)) = j ∧ Lt (par (.Xi j B)) (.Xi j B)) :=
  (par_spec hu trivial).elim (fun h => by rw [h]; exact ⟨.zero, nofun⟩) fun h => ⟨h.1, fun _ => ⟨h.2.2.1, h.2.2.2⟩⟩

/-- `Ξ_j(B)` と、そこへの崩壊の列 -/
theorem two_stk (hu : WNF (.Xi j B)) (hy : WNF y) (h : Two j B y) : stk y = stk (bs j B) ++ [en y] := by
  have hB := hu.xi.2.1
  have ⟨hp, hp'⟩ := par_xi hu
  obtain ⟨s, h1, h2, h3⟩ := up_ge (j := j) hB hp fun n => (hp' n).1
  have ny : nb y := (h.spec hy).2.2.2.2.1.nb
  have he : (en y).t = 2 ∧ (en y).d = B := by obtain rfl | ⟨a, rfl⟩ := h <;> exact ⟨rfl, rfl⟩
  rw [stk_nb ny, (h.spec hy).2.2.2.1, h1, put_app]
  · refine congrArg _ ?_
    cases s with
    | nil => rfl
    | cons f s =>
      rw [put, ite_eq_right]
      have hf := h3 f List.mem_cons_self
      have wf := (stk_eW hp (f := f) (h1 ▸ List.mem_append_right _ List.mem_cons_self)).1
      rintro (k | ⟨k, k'⟩)
      · rw [he.1] at k; exact hf.elim (fun h => by have : f.t < 2 := h; omega) fun h => by have : f.t = 2 := h.1; omega
      · rw [he.1] at k; rw [he.2] at k'
        exact hf.elim (fun h => by have : f.t < 2 := h; omega) fun h => Lt.asymmY hB wf k' h.2
  · intro f hf
    have h4 := h2 f hf
    have hf' : f ∈ stk (par (.Xi j B)) := h1 ▸ List.mem_append_left _ hf
    have wf := (stk_eW hp hf').1
    have h5 := no_tie (x := .Xi j B) trivial hf'
    obtain h6 | h6 := Nat.lt_or_ge 2 f.t
    · exact .inl (by rw [he.1]; exact h6)
    · have h7 : f.t = 2 := Nat.le_antisymm h6 (Nat.le_of_not_lt fun k => h4 (.inl k))
      refine .inr ⟨by rw [he.1, h7], ?_⟩
      rw [he.2]
      exact (triY hB wf).resolve_right fun k => k.elim (fun k => h5 ⟨h7, k.symm⟩) fun k => h4 (.inr ⟨h7, k⟩)

/-- `Ξ_j(B)` より小さい項の列 -/
theorem xi_ext (hE : Gd E) (hu : WNF (.Xi j B)) (hz : In E (.Xi j B) z) (nz : nb z) (hl : lev z = j) (h : LLt (stk (bs j B)) (stk z)) :
    ∃ f r, stk z = stk (bs j B) ++ f :: r ∧ ((∀ e, e ∈ f :: r → dl e ⟨2, B, none⟩) ∨
      ∃ a, f = ⟨2, B, some a⟩ ∧ In E (.Xi j B) (.Psi (.Xi j B) a) ∧ Le (.Psi (.Xi j B) a) z ∧ nm (.Psi (.Xi j B) a) ≤ nm z ∧
        stk (.Psi (.Xi j B) a) = stk (bs j B) ++ [f]) := by
  have wb : WNF (bs j B) := (up_spec (Q := WNF) (fun _ h n h0 => ((par_spec h n).resolve_left h0).1) (par_xi hu).1).elim
    (fun h => by rw [bs, h]; exact .zero) (·.2.2)
  have h1 := stk_lt hz.w hu nz.prin rfl hl hz.lt
  rw [two_stk hu hu (.inl rfl)] at h1
  obtain ⟨f, r, h2, h3⟩ := between (fun f => stk_eW wb) (fun f => stk_eW hz.w) h h1
  refine ⟨f, r, h2, ?_⟩
  have h2' : stk z = (stk (bs j B) ++ [f]) ++ r := by rw [h2, List.append_assoc]; rfl
  have wf := (stk_eW hz.w (f := f) (h2 ▸ List.mem_append_right _ List.mem_cons_self)).1
  obtain h3 | ⟨h3, h4, h5⟩ := h3
  · refine .inl fun e he => (List.mem_cons.1 he).elim (· ▸ h3) fun he => ?_
    have h4 := sorted_app h2' (f := f) (by simp) he
    exact h4.trans h3 (stk_eW hz.w (f := e) (h2' ▸ List.mem_append_right _ he)).1 wf hu.xi.2.1
  · obtain ⟨t, D, _ | a⟩ := f
    · exact h5.elim
    obtain rfl : t = 2 := h3
    obtain rfl : D = B := h4
    obtain ⟨y, h6, h7, h8, h9, h10, h11, h12⟩ := hz.item hE hu h2
    have h13 := two_of h6.w h7 (h12 ▸ rfl)
    rw [← h12, h8, hl] at h13
    obtain rfl | ⟨a', rfl⟩ := h13
    · cases h12
    · obtain rfl : a = a' := by injection h12 with _ _ h; exact Option.some.inj h
      exact .inr ⟨a, rfl, h6, h10, h9, h11⟩

/-- 列に `Ψ_{Ξ_j(B)}(a)` の項目があれば、`up` は同じ形で引数が `a` 以上のものを見つける -/
theorem up_psi {c r : List Ent} : ∀ {x}, WNF x → lev x = j → stk x = c ++ ⟨2, B, some a⟩ :: r →
    ∃ a', up (isPsi (.Xi j B)) x = .Psi (.Xi j B) a' ∧ Le a a' := by
  intro x
  induction x using size_induction generalizing r with
  | h x ih =>
    intro hx hl h
    have nx : nb x := Decidable.byContradiction fun k => by rw [stk_not k] at h; cases c <;> cases h
    have h' := h
    rw [stk_nb nx] at h
    rw [up_nb nx]
    split <;> rename_i hp
    · cases x with
      | Psi π a' =>
        simp only [isPsi, beq_iff_eq] at hp
        subst hp
        refine ⟨a', rfl, ?_⟩
        obtain ⟨c', h1⟩ := stk_last (x := .Psi (.Xi j B) a') trivial
        have hm : (⟨2, B, some a⟩ : Ent) ∈ stk (.Psi (.Xi j B) a') := h' ▸ List.mem_append_right _ List.mem_cons_self
        rw [h1] at hm
        obtain hm | hm := List.mem_append.1 hm
        · have := sorted_app h1 hm List.mem_cons_self
          exact this.elim (fun k => absurd k (Nat.lt_irrefl _)) fun k => (Lt.irrefl _ k.2).elim
        · have := List.mem_singleton.1 hm
          injection this with _ _ h; exact .inl (Option.some.inj h)
      | _ => cases hp
    · obtain ⟨_, h1⟩ | ⟨r', h1⟩ := put_pre h
      · have h2 := two_of hx nx (h1 ▸ rfl)
        rw [← h1, hl] at h2
        obtain rfl | ⟨a', rfl⟩ := h2
        · cases h1
        · exact (hp (by simp only [isPsi, beq_self_eq_true])).elim
      · have h0 : par x ≠ .zero := fun k => by rw [k, stk_zero] at h1; cases c <;> cases h1
        have hP := (par_spec hx nx).resolve_left h0
        exact ih _ (size_par nx) hP.1 (hP.2.2.1.trans hl) h1

theorem le_of_ent (h : eLt ⟨2, B, some a⟩ ⟨2, B, some b⟩ ∨ (⟨2, B, some a⟩ : Ent) = ⟨2, B, some b⟩) : Le a b := by
  obtain ((h | ⟨_, h⟩) | ⟨_, _, h⟩) | h := h
  · exact absurd h (Nat.lt_irrefl _)
  · exact (Lt.irrefl _ h).elim
  · exact .inr h
  · injection h with _ _ h; exact .inl (Option.some.inj h)

/-- `Ψ_{Ξ_j(B)}(a) < d < Ξ_j(B)` なら、`d` 自身か、`up` で見つかる項が、`a` 以上の引数を持つ -/
theorem above (hu : WNF (.Xi j B)) (hd : WNF d) (pd : isPrincipal d = true) (h : Lt d (.Xi j B)) (hy : WNF (.Psi (.Xi j B) a))
    (h' : Lt (.Psi (.Xi j B) a) d) : ∃ a₂, WNF a₂ ∧ Le a a₂ ∧ (d = .Psi (.Xi j B) a₂ ∨
      ∃ a₃, up (isPsi (.Xi j B)) (par d) = .Psi (.Xi j B) a₃ ∧ Le a₂ a₃) := by
  have hl : lev d = j := Nat.le_antisymm (lev_le_of_lt_gen h) (lev_le_of_lt_gen h')
  have nd : nb d := (nb_or_M pd).resolve_right fun ⟨m, e⟩ => by
    subst e; exact Lt.asymmY hy hd h' (bot_lt (.inr ⟨_, _, _, rfl⟩) hy (Nat.le_of_eq hl))
  have wb : WNF (bs j B) := (up_spec (Q := WNF) (fun _ h n h0 => ((par_spec h n).resolve_left h0).1) (par_xi hu).1).elim
    (fun h => by rw [bs, h]; exact .zero) (·.2.2)
  have h1 := two_stk hu hy (.inr ⟨a, rfl⟩)
  have h2 := stk_lt hy hd rfl nd.prin hl.symm h'
  have h3 : LLt (stk (bs j B)) (stk (.Psi (.Xi j B) a)) := by
    rw [h1]
    have := LLt_app_left (s := stk (bs j B)) (t := []) (q := [en (.Psi (.Xi j B) a)]) trivial
    rwa [List.append_nil] at this
  obtain ⟨f, r, h4, h5⟩ := xi_ext .nil hu ⟨hd, h, nofun⟩ nd hl (LLt.trs wb hy (fun _ => stk_eW hd) h3 h2)
  rw [h1, h4] at h2
  have h6 : eLt ⟨2, B, some a⟩ f ∨ (⟨2, B, some a⟩ : Ent) = f := (LLt_app' h2).imp id (·.1)
  obtain h5 | ⟨a₂, rfl, h7, _, _, h8⟩ := h5
  · have h5 := h5 f List.mem_cons_self
    refine absurd ?_ (eLt_irrefl (e := ⟨2, B, some a⟩))
    have wf := (stk_eW hd (f := f) (h4 ▸ List.mem_append_right _ List.mem_cons_self)).1
    have h9 : dl ⟨2, B, some a⟩ ⟨2, B, some a⟩ := h6.elim (fun h => h.dl h5 hu.xi.2.1 wf hu.xi.2.1) fun h => by rw [← h] at h5; exact h5
    exact .inl h9
  · refine ⟨a₂, h7.w.psi.aF, le_of_ent h6, ?_⟩
    · have h9 := h4
      rw [stk_nb nd] at h9
      obtain ⟨h10, h11⟩ | ⟨r', h10⟩ := put_pre h9
      · rw [← stk_nb nd, ← h8] at h10
        exact .inl (stk_inj hd h7.w nd.prin rfl hl h10)
      · have h0 : par d ≠ .zero := fun k => by rw [k, stk_zero] at h10; exact absurd h10.symm (List.append_ne_nil_of_right_ne_nil _ nofun)
        have hP := (par_spec hd nd).resolve_left h0
        exact .inr (up_psi hP.1 (hP.2.2.1.trans hl) h10)

theorem bs_wnf (hu : WNF (.Xi j B)) : WNF (bs j B) :=
  (up_spec (Q := WNF) (fun _ h n h0 => ((par_spec h n).resolve_left h0).1) (par_xi hu).1).elim (fun h => by rw [bs, h]; exact .zero) (·.2.2)

theorem bs_lt (hu : WNF (.Xi j B)) (hy : WNF y) (h : Two j B y) : LLt (stk (bs j B)) (stk y) := by
  rw [two_stk hu hy h]
  have := LLt_app_left (s := stk (bs j B)) (t := []) (q := [en y]) trivial
  rwa [List.append_nil] at this

namespace Cx

variable (C : Cx A κ j E (.Xi j B))
include C

theorem mkB (w0 : w = .zero ∨ In E (.Xi j B) w ∧ IsOF w ∧ lev w = j)
    (ext : ∀ z, In E (.Xi j B) z → nb z → lev z = j → Lt w z → ∃ s, s ≠ [] ∧ stk z = stk w ++ s ∧ ∀ f, f ∈ s → dl f ⟨2, B, none⟩)
    (top : ∀ f, f ∈ stk w → ¬ dl f ⟨2, B, none⟩) : Pr j E (.Xi j B) w B :=
  have hB := C.wu.xi.2.1
  have H e (he : e ∈ E) := Two.lt (.inl rfl) C.wu (C.gd.wnf e he).2 (C.ku e he) (Lt.asymmY (C.gd.wnf e he).2 C.wu (C.lt e he))
  { w0 := w0, ext := ext, top := top, wb := hB, kb := fun e he => (H e he).2, ble := fun e he => .inr (H e he).1
    bu := inC_of_fr B C.wu.xi.2.2 (fun _ _ k => k) fun l hl => inC_of_lt C.wu (wnf_fr hB hl) (k2xY C.wu l hl)
    bB := fun _ e => by cases e; exact .inl rfl }

theorem bs0 : bs j B = .zero ∨ In E (.Xi j B) (bs j B) ∧ IsOF (bs j B) ∧ lev (bs j B) = j := by
  by_cases h0 : par (.Xi j B) = .zero
  · exact .inl (by rw [bs, h0]; exact up_not id)
  have hp := (par_spec C.wu trivial).resolve_left h0
  refine (up_spec (Q := fun x => In E (.Xi j B) x ∧ lev x = j) (fun x h n h0 => ⟨h.1.par C.gd C.wu n h0,
    ((par_spec h.1.w n).resolve_left h0).2.2.1.trans h.2⟩) ⟨⟨hp.1, hp.2.2.2, fun e he => inC_par (C.gd.wnf e he).2 C.wu trivial
      (C.ku e he) h0⟩, hp.2.2.1⟩).imp id fun ⟨h1, h2, h3, h4⟩ => ⟨h3, ?_, h4⟩
  rw [ge_iff] at h1
  exact ((two_of h3.w h2 h1.1.2).spec h3.w).2.2.2.2.1

theorem bs_top : ∀ f, f ∈ stk (bs j B) → ¬ dl f ⟨2, B, none⟩ :=
  have hp := par_xi C.wu
  have ⟨_, _, h, _⟩ := up_ge C.wu.xi.2.1 hp.1 fun n => (hp.2 n).1; h

omit C in
theorem w0_lt (hz : WNF z) (h : Lt w z) (nz : nb z) (lz : lev z = j) (h0 : w = .zero ∨ WNF w ∧ isPrincipal w = true ∧ lev w = j) :
    LLt (stk w) (stk z) := by
  obtain rfl | ⟨h1, h2, h3⟩ := h0
  · rw [stk_zero]
    cases e : stk z with
    | nil => exact stk_ne nz e
    | cons => trivial
  · exact stk_lt h1 hz h2 nz.prin (h3.trans lz.symm) h

/-- `Ψ_{Ξ_j(B)}(a)` より大きい項は、`a` 以上の引数の `Ψ_{Ξ_j(B)}(a')` を延ばしたもの -/
theorem ext_psi (hq : WNF (.Psi (.Xi j B) a)) (hz : In E (.Xi j B) z) (pz : isPrincipal z = true) (h : Lt (.Psi (.Xi j B) a) z) :
    nb z ∧ lev z = j ∧ ∃ a' r, stk z = stk (.Psi (.Xi j B) a') ++ r ∧ Le a a' ∧ In E (.Xi j B) (.Psi (.Xi j B) a') ∧
      nm (.Psi (.Xi j B) a') ≤ nm z ∧ (a = a' → r ≠ []) ∧ ∀ f, f ∈ r → dl f ⟨2, B, none⟩ := by
  have ⟨nz, lz⟩ := C.nb_of_gt' hz pz hq (.inr ⟨_, _, _, rfl⟩) rfl h
  refine ⟨nz, lz, ?_⟩
  have h1 := Cx.w0_lt hz.w h nz lz (.inr ⟨hq, rfl, rfl⟩)
  have h2 := bs_lt C.wu hq (.inr ⟨a, rfl⟩)
  obtain ⟨f, r, h4, h5⟩ := xi_ext C.gd C.wu hz nz lz (LLt.trs (bs_wnf C.wu) hq (fun _ => stk_eW hz.w) h2 h1)
  have h1' := h1
  rw [two_stk C.wu hq (.inr ⟨a, rfl⟩), h4] at h1
  have h6 : eLt ⟨2, B, some a⟩ f ∨ (⟨2, B, some a⟩ : Ent) = f := (LLt_app' h1).imp id (·.1)
  obtain h5 | ⟨a₂, rfl, h7, _, h9, h8⟩ := h5
  · exfalso
    have h5 := h5 f List.mem_cons_self
    refine eLt_irrefl (e := ⟨2, B, some a⟩) ?_
    have wf := (stk_eW hz.w (f := f) (h4 ▸ List.mem_append_right _ List.mem_cons_self)).1
    exact .inl (h6.elim (fun h => h.dl h5 C.wu.xi.2.1 wf C.wu.xi.2.1) fun h => by rw [← h] at h5; exact h5)
  · have h10 : stk z = stk (.Psi (.Xi j B) a₂) ++ r := by rw [h4, h8, List.append_assoc]; rfl
    refine ⟨a₂, r, h10, le_of_ent h6, h7, h9, fun e hr => ?_, fun f hf => ?_⟩
    · subst e; rw [hr, List.append_nil] at h10
      rw [h10] at h1'; exact LLt_irrefl h1'
    · exact sorted_app h10 (f := ⟨2, B, some a₂⟩) (by rw [h8]; simp) hf

theorem two_top (hy : WNF y) (h : Two j B y) : ∀ f, f ∈ stk y → ¬ dl f ⟨2, B, none⟩ := fun f hf => by
  rw [two_stk C.wu hy h] at hf
  obtain hf | hf := List.mem_append.1 hf
  · exact C.bs_top f hf
  · rw [List.mem_singleton.1 hf]
    obtain rfl | ⟨a, rfl⟩ := h <;> exact fun k => k.elim (Nat.lt_irrefl _) fun k => Lt.irrefl _ k.2

omit C in
/-- `Pr` から近似の仕様が出る -/
theorem fin {u : Tm} (C : Cx A κ j E u) (P : Pr j E u w b) : SpP (κ + 1) E u (bel A (κ + 1) j E u (κ + 1) w b) :=
  have h := Pr.spec C P (Nat.le_add_left _ _) nofun
  ⟨h.1, .inr h.2, fun _ h => by obtain e | ⟨_, e⟩ := C.sh <;> rw [e] at h <;> cases h⟩

end Cx

theorem Gd.shape (h : Gd ((g, d) :: E)) : ((∃ π, d = .Psi π g) ∨ (∃ j B, d = .Xi j B ∧ Le g B) ∨ ∃ j, d = .M j) ∧
    Gd E ∧ K E d ∧ (E = [] → Lt d (.Om .zero)) ∧ ∀ e, e ∈ E → Lt e.2 d := by
  cases h with
  | cons h1 _ _ _ _ h2 h3 h4 h5 => exact ⟨h4, h1, h2, h5, fun e he => (h3 e he).1⟩

theorem xi_spec (C : Cx A κ j ((g, d) :: E) (.Xi j B)) :
    SpP (κ + 1) ((g, d) :: E) (.Xi j B) (xi A (κ + 1) j B ((g, d) :: E)) := by
  have hu := C.wu
  have hB := hu.xi.2.1
  have ⟨hg, hd⟩ := C.gd.wnf _ List.mem_cons_self
  have hdu := C.lt _ List.mem_cons_self
  have ⟨hsh, hE, kd, _⟩ := C.gd.shape
  have pd : isPrincipal d = true := by obtain ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl⟩ := hsh <;> rfl
  have hK {a : Tm} (hy : In ((g, d) :: E) (.Xi j B) (.Psi (.Xi j B) a)) (h : ¬ Lt (.Psi (.Xi j B) a) d) : Lt a g :=
    ((inC_psi_iff.1 (hy.k _ List.mem_cons_self)).resolve_left h).2.2
  -- `par d` からさかのぼって見つかる `Ψ_{Ξ_j(B)}(a₃)`
  have hch : up (isPsi (.Xi j B)) (par d) = .zero ∨ ∃ a₃, up (isPsi (.Xi j B)) (par d) = .Psi (.Xi j B) a₃ ∧ In E (.Xi j B) (.Psi (.Xi j B) a₃) ∧
      Lt (.Psi (.Xi j B) a₃) d ∧ (Tm.Psi (.Xi j B) a₃).size ≤ (par d).size := by
    by_cases h0 : par d = .zero
    · exact .inl (by rw [h0]; exact up_not id)
    have nd : nb d := (nb_or_M pd).resolve_right fun ⟨m, e⟩ => h0 (e ▸ rfl)
    have hp := (par_spec hd nd).resolve_left h0
    refine (up_spec (Q := fun x => In E (.Xi j B) x ∧ Lt x d ∧ x.size ≤ (par d).size) (fun x h n h0 =>
      have hp := (par_spec h.1.w n).resolve_left h0
      ⟨h.1.par hE hu n h0, transY hp.1 h.1.w hd hp.2.2.2 h.2.1, Nat.le_trans (Nat.le_of_lt (size_par n)) h.2.2⟩)
      ⟨In.par ⟨hd, hdu, kd⟩ hE hu nd h0, hp.2.2.2, Nat.le_refl _⟩).imp id fun ⟨h1, _, h3⟩ => ?_
    generalize up (isPsi (.Xi j B)) (par d) = w at h1 h3
    cases w with
    | Psi π a => simp only [isPsi, beq_iff_eq] at h1; subst h1; exact ⟨a, rfl, h3⟩
    | _ => cases h1
  rw [xi]
  simp only
  split <;> rename_i h1
  · -- `d` が `Ψ_{Ξ_j(B)}(a₃)`（`a₃ ≥ g`）から作られているとき
    obtain ⟨a₃, h2, h3, h4, h5⟩ := hch.resolve_left h1.1
    have h1 := h1.2
    rw [h2] at h1 ⊢
    have ha₃ := h3.w.psi.aF
    have hin : In ((g, d) :: E) (.Xi j B) (.Psi (.Xi j B) a₃) := ⟨h3.w, h3.lt, K_cons.2 ⟨inC_of_lt hd h3.w h4, h3.k⟩⟩
    refine C.fin (C.mkB (.inr ⟨hin, .inr ⟨_, _, _, rfl⟩, rfl⟩) (fun z hz nz lz h => ?_) (C.two_top h3.w (.inr ⟨_, rfl⟩)))
    obtain ⟨_, _, a', r, h6, h7, h8, _, h9, h10⟩ := C.ext_psi h3.w hz nz.prin h
    have ha' := h8.w.psi.aF
    have h11 : Le a' a₃ := by
      by_cases k : Lt (.Psi (.Xi j B) a') d
      · obtain ⟨a₂, ha₂, h12, h13 | ⟨a₄, h13, h14⟩⟩ := above hu hd pd hdu h8.w k
        · exfalso
          rw [show d = _ from h13] at h5
          have := size_mx (n := j) (R := .M j) (d := B)
          simp only [par, Tm.size] at h5; omega
        · rw [h2] at h13; injection h13 with _ h13; subst h13
          exact le_transY ha' ha₂ ha₃ h12 h14
      · exact .inr (lt_of_lt_of_leY ha' hg ha₃ (hK h8 k) (le_of_not_ltY ha₃ hg h1))
    obtain rfl := le_antisymmY ha₃ ha' h7 h11
    exact ⟨r, h9 rfl, h6, h10⟩
  -- `Ψ_{Ξ_j(B)}(a)` の引数は `g` 未満
  have hG {a : Tm} (hy : In ((g, d) :: E) (.Xi j B) (.Psi (.Xi j B) a)) : Lt a g := by
    by_cases k : Lt (.Psi (.Xi j B) a) d
    · have ha := hy.w.psi.aF
      obtain ⟨a₂, ha₂, h12, h13 | ⟨a₄, h13, h14⟩⟩ := above hu hd pd hdu hy.w k
      · have h13 : d = .Psi (.Xi j B) a₂ := h13
        obtain ⟨π, h⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ := hsh <;> rw [h] at h13
        · injection h13 with h15 h13
          rw [h, h15, lt_psi_psi_same] at k; exact k
        · cases h13
        · cases h13
      · have h15 : Lt a₄ g := Decidable.byContradiction fun k => h1 (by rw [h13]; exact ⟨nofun, k⟩)
        obtain h | ⟨a₅, h, h16, _⟩ := hch
        · rw [h] at h13; cases h13
        · rw [h] at h13; injection h13 with _ h13; subst h13
          exact lt_of_le_of_ltY ha h16.w.psi.aF hg (le_transY ha ha₂ h16.w.psi.aF h12 h14) h15
    · exact hK hy k
  split <;> rename_i h2
  · have S := C.hA C.gd C.pos nofun hg (C.pos _ List.mem_cons_self) C.gd.K_top
    generalize A ((g, d) :: E) g = x₀ at *
    have ⟨hC, hH⟩ := arg_self C.gd C.lt hu S
    have hP0 := C.mkB (w := bs j B) C.bs0
    have hkB : K ((g, d) :: E) B := fun e he =>
      (Two.lt (.inl rfl) hu (C.gd.wnf e he).2 (C.ku e he) (Lt.asymmY (C.gd.wnf e he).2 hu (C.lt e he))).2
    have hbu : inC B B (.Xi j B) = true := inC_of_fr B hu.xi.2.2 (fun _ _ k => k) fun l hl => inC_of_lt hu (wnf_fr hB hl) (k2xY hu l hl)
    have ws := succT_WNF hB
    have hs1 := nm_succT hB
    have key : ∃ x, x = (if Lt B x₀ then x₀ else succT B) ∧ In ((g, d) :: E) g x ∧ Lt B x ∧ inC x x (.Xi j B) = true ∧
        (∀ a, In ((g, d) :: E) g a → nm (.Psi (.Xi j B) a) ≤ nm x → Lt a x) ∧ ∀ a, In ((g, d) :: E) g a → Lt x a →
          κ ≤ nm a ∧ nm (.Psi (.Xi j B) x) ≤ nm (.Psi (.Xi j B) a) ∧ κ ≤ nm x := by
      refine ⟨_, rfl, ?_⟩
      split <;> rename_i h3
      · refine ⟨S.mem, h3, hC, fun a h hn => hH a h.w h.k h.lt (by simp only [nm] at hn; omega), fun a h k => ?_⟩
        have := S.up a h trivial k
        exact ⟨this.1, by simp only [nm]; omega, S.big.resolve_right fun h' => h' a h trivial k⟩
      · have h4 := lt_of_le_of_ltY S.mem.w hB ws (le_of_not_ltY hB S.mem.w h3) (lt_succT B)
        have h5 : In ((g, d) :: E) g (succT B) := ⟨ws, h2, fun e he => inC_succT (hkB e he) (C.pos e he)⟩
        refine ⟨h5, lt_succT B, inC_succT (mono_g hB hB ws hbu (.inr (lt_succT B))) (succT_ne_zero B), fun a h hn => ?_, fun a h k => ?_⟩
        · exfalso; simp only [nm, isXi, Bool.toNat_true] at hn; omega
        · have := S.up a h trivial (transY S.mem.w ws h.w h4 k)
          exact ⟨this.1, by simp only [nm, isXi, Bool.toNat_true]; omega, (S.up _ h5 trivial h4).1⟩
    obtain ⟨x, hx, ⟨wx, xg, kx⟩, Bx, h3, h4, h5⟩ := key
    rw [← hx]
    have hin {a : Tm} (hy : In ((g, d) :: E) (.Xi j B) (.Psi (.Xi j B) a)) : In ((g, d) :: E) g a :=
      ⟨hy.w.psi.aF, hG hy, K_psi C.gd.wnf hy.w hy.k fun e he => .inr (lt_of_lt_of_leY hy.w.psi.aF hg (C.gd.wnf e he).1 (hG hy) (C.gd.top e he).1)⟩
    have hq : WNF (.Psi (.Xi j B) x) := psi_nf C.gd.wnf C.lt hu (.inr (.inr ⟨_, _, rfl⟩)) wx kx (fun _ _ e => by cases e; exact Bx) h3
      fun a hy ky hn => h4 a (hin ⟨hy, lt_psi_targetY hy, ky⟩) hn
    have hIn : In ((g, d) :: E) (.Xi j B) (.Psi (.Xi j B) x) := ⟨hq, lt_psi_targetY hq, fun e he => inC_psi_iff.2 (.inr ⟨C.ku e he, kx e he,
      lt_of_lt_of_leY wx hg (C.gd.wnf e he).1 xg (C.gd.top e he).1⟩)⟩
    by_cases h6 : κ + 1 ≤ nm (.Psi (.Xi j B) x)
    · rw [bel, ite_eq_left h6]
      refine ⟨⟨hIn, fun z hz pz h => ?_, .inl h6⟩, .inr rfl, fun _ h => by cases h⟩
      obtain ⟨_, _, a', _, _, h7, h8, h9, _⟩ := C.ext_psi hq hz pz h
      obtain rfl | h7 := h7
      · exact ⟨by omega, by omega⟩
      · have := h5 a' (hin h8) h7; exact ⟨by omega, by omega⟩
    · refine C.fin (C.mkB (.inr ⟨hIn, .inr ⟨_, _, _, rfl⟩, rfl⟩) (fun z hz nz lz h => ?_) (C.two_top hq (.inr ⟨_, rfl⟩)))
      obtain ⟨_, _, a', r, h7, h8, h9, _, h10, h11⟩ := C.ext_psi hq hz nz.prin h
      obtain rfl | h8 := h8
      · exact ⟨r, h10 rfl, h7, h11⟩
      · have := (h5 a' (hin h9) h8).2.2
        exfalso; simp only [nm] at h6; omega
  · -- `Ψ_{Ξ_j(B)}(a)` は無い
    refine C.fin (C.mkB C.bs0 (fun z hz nz lz h => ?_) C.bs_top)
    obtain ⟨f, r, h3, h4⟩ := xi_ext C.gd hu hz nz lz (Cx.w0_lt hz.w h nz lz (C.bs0.imp id fun h => ⟨h.1.w, h.2.1.principal, h.2.2⟩))
    refine ⟨f :: r, nofun, h3, h4.resolve_right fun ⟨a, _, h5, _⟩ => h2 ?_⟩
    have ha := h5.w.psi.aF
    exact lt_of_le_of_ltY (succT_WNF hB) ha hg (succT_leY hB ha (h5.w.psi.act _ _ rfl)) (hG h5)

end MahloOCF.FS
