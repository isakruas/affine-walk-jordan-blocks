/-
  Copyright (c) 2026 Isak Paulo de Andrade Ruas. Released under the MIT license (see LICENSE).

  Sections 2 and 3 of the paper on the function side: the level spaces `V_h`, the fibre sums
  `S_h` and the spaces `F_h`, the operators `M_u`, `X_γ`, `Ψ_j(t)` and `D`, the identities
  (1)–(3), Lemma 2.1, Lemma 3.1 (fibre sweep), Lemma 3.2 (periodicity) and Theorem 3.3
  (level drop), as stated in the paper. The bridge `V_h = W.Wv (a - h)` connects them with the
  Fourier-side proof of `Levels.lean` and `Upper.lean`.
-/
import AffineWalk.Upper

namespace AffineWalk

namespace Walk

open Finset

variable (W : Walk)

/-! ### Levels and operators over an arbitrary commutative ring -/

section Ring

variable (R : Type*) [CommRing R]

/-- The level space `V_h`: the functions of `r mod p ^ h` (Section 2 of the paper). For `h ≥ a`
this is the whole space. -/
def V (h : ℕ) : Submodule R (ZMod W.N → R) where
  carrier := {f | ∀ r t : ZMod W.N, f (r + (W.p : ZMod W.N) ^ h * t) = f r}
  add_mem' {f g} hf hg r t := by
    simp only [Set.mem_ofPred_eq] at hf hg
    simp only [Pi.add_apply, hf, hg]
  zero_mem' _ _ := rfl
  smul_mem' k f hf r t := by
    simp only [Set.mem_ofPred_eq] at hf
    simp only [Pi.smul_apply, hf]

theorem mem_V {h : ℕ} {f : ZMod W.N → R} :
    f ∈ W.V R h ↔ ∀ r t : ZMod W.N, f (r + (W.p : ZMod W.N) ^ h * t) = f r := Iff.rfl

theorem V_mono {h h' : ℕ} (hh : h ≤ h') : W.V R h ≤ W.V R h' := by
  intro f hf r t
  have e : (W.p : ZMod W.N) ^ h' * t = (W.p : ZMod W.N) ^ h * ((W.p : ZMod W.N) ^ (h' - h) * t) :=
    by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hh]
  rw [e, hf]

theorem V_eq_top {h : ℕ} (hh : W.a ≤ h) : W.V R h = ⊤ := by
  refine eq_top_iff.mpr fun f _ r t => ?_
  rw [W.p_pow_eq_zero hh, zero_mul, add_zero]

/-- `V_a` is the whole space. -/
theorem V_a : W.V R W.a = ⊤ := W.V_eq_top R le_rfl

/-- `V_0` is the space of constant functions. -/
theorem mem_V_zero {f : ZMod W.N → R} : f ∈ W.V R 0 ↔ ∃ z : R, f = fun _ => z := by
  constructor
  · intro hf
    refine ⟨f 0, funext fun r => ?_⟩
    have := hf 0 r
    rwa [pow_zero, one_mul, zero_add] at this
  · rintro ⟨z, rfl⟩ _ _
    rfl

/-- The fibre sum `(S_h g)(r) = ∑_{0 ≤ β < p} g(r + β p^(h-1))`. -/
def S (h : ℕ) : Module.End R (ZMod W.N → R) where
  toFun g r := ∑ β ∈ range W.p, g (r + (β : ZMod W.N) * (W.p : ZMod W.N) ^ (h - 1))
  map_add' f g := by
    funext r
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' k f := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]

theorem S_apply (h : ℕ) (g : ZMod W.N → R) (r : ZMod W.N) :
    W.S R h g r = ∑ β ∈ range W.p, g (r + (β : ZMod W.N) * (W.p : ZMod W.N) ^ (h - 1)) := rfl

/-- `F_h = {g ∈ V_h : S_h g = 0}`. -/
def F (h : ℕ) : Submodule R (ZMod W.N → R) := W.V R h ⊓ LinearMap.ker (W.S R h)

theorem mem_F {h : ℕ} {g : ZMod W.N → R} : g ∈ W.F R h ↔ g ∈ W.V R h ∧ W.S R h g = 0 :=
  Iff.rfl

/-- The dilation `(M_u f)(r) = f(u r)`. -/
def Mu (u : ZMod W.N) : Module.End R (ZMod W.N → R) where
  toFun f r := f (u * r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem Mu_apply (u : ZMod W.N) (f : ZMod W.N → R) (r : ZMod W.N) :
    W.Mu R u f r = f (u * r) := rfl

/-- The contracting branch `(X_γ f)(r) = f(m r + γ)`. -/
def Xg (γ : ZMod W.N) : Module.End R (ZMod W.N → R) where
  toFun f r := f ((W.m : ZMod W.N) * r + γ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem Xg_apply (γ : ZMod W.N) (f : ZMod W.N → R) (r : ZMod W.N) :
    W.Xg R γ f r = f ((W.m : ZMod W.N) * r + γ) := rfl

/-- `Ψ_j(t) = ∑_{0 ≤ t₁ < ⋯ < t_j < t} X_{d^{t₁} c} ⋯ X_{d^{t_j} c}`, defined by the recursion
`Ψ_0(t) = 1`, `Ψ_{l+1}(0) = 0`, `Ψ_{l+1}(t+1) = Ψ_{l+1}(t) + Ψ_l(t) X_{d^t c}` of the paper
(split according to whether `t_{l+1} = t`). -/
noncomputable def Psi : ℕ → ℕ → Module.End R (ZMod W.N → R)
  | 0, _ => 1
  | _ + 1, 0 => 0
  | l + 1, t + 1 => Psi (l + 1) t + Psi l t * W.Xg R ((W.d : ZMod W.N) ^ t * W.c)

theorem Psi_zero_left (t : ℕ) : W.Psi R 0 t = 1 := by rw [Psi]

theorem Psi_succ_zero (l : ℕ) : W.Psi R (l + 1) 0 = 0 := by rw [Psi]

theorem Psi_succ_succ (l t : ℕ) : W.Psi R (l + 1) (t + 1) =
    W.Psi R (l + 1) t + W.Psi R l t * W.Xg R ((W.d : ZMod W.N) ^ t * W.c) := by
  rw [Psi]

theorem Psi_eq_zero_of_lt : ∀ (j t : ℕ), t < j → W.Psi R j t = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | l + 1, 0, _ => W.Psi_succ_zero R l
  | l + 1, t + 1, h => by
    rw [W.Psi_succ_succ, Psi_eq_zero_of_lt (l + 1) t (by omega),
      Psi_eq_zero_of_lt l t (by omega), zero_mul, add_zero]

/-- `D = P^L - 1`. -/
noncomputable def D : Module.End R (ZMod W.N → R) := W.P R ^ W.ord - 1

/-! #### The operator identities of Section 2 -/

/-- `P = (1 + X_c) M_λ`, with `λ = d⁻¹`. -/
theorem P_eq_Xg_Mu : W.P R = (1 + W.Xg R W.c) * W.Mu R (W.d : ZMod W.N)⁻¹ := by
  refine LinearMap.ext fun f => funext fun r => ?_
  simp only [P, Pw_apply, one_mul, mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
    Pi.add_apply, Mu_apply, Xg_apply]

theorem Mu_mul_Xg_of_mul_eq_one {u δ : ZMod W.N} (hu : u * δ = 1) (γ : ZMod W.N) :
    W.Mu R u * W.Xg R γ = W.Xg R (δ * γ) * W.Mu R u := by
  refine LinearMap.ext fun f => funext fun r => ?_
  simp only [mul_apply_eq_comp, Mu_apply, Xg_apply]
  congr 1
  linear_combination (-γ) * hu

/-- `M_λ X_γ = X_{dγ} M_λ`. -/
theorem Mu_mul_Xg (γ : ZMod W.N) :
    W.Mu R (W.d : ZMod W.N)⁻¹ * W.Xg R γ = W.Xg R ((W.d : ZMod W.N) * γ) *
      W.Mu R (W.d : ZMod W.N)⁻¹ :=
  W.Mu_mul_Xg_of_mul_eq_one R W.inv_mul_d γ

theorem Mu_pow (u : ZMod W.N) (n : ℕ) : W.Mu R u ^ n = W.Mu R (u ^ n) := by
  induction n with
  | zero =>
    refine LinearMap.ext fun f => funext fun r => ?_
    simp only [pow_zero, one_apply_eq_self, Mu_apply, one_mul]
  | succ n ih =>
    refine LinearMap.ext fun f => funext fun r => ?_
    rw [pow_succ, mul_apply_eq_comp, ih]
    simp only [Mu_apply]
    congr 1
    ring

theorem Mu_pow_mul_Xg (t : ℕ) (γ : ZMod W.N) :
    W.Mu R (W.d : ZMod W.N)⁻¹ ^ t * W.Xg R γ =
      W.Xg R ((W.d : ZMod W.N) ^ t * γ) * W.Mu R (W.d : ZMod W.N)⁻¹ ^ t := by
  rw [W.Mu_pow]
  exact W.Mu_mul_Xg_of_mul_eq_one R (by rw [← mul_pow, W.inv_mul_d, one_pow]) γ

theorem inv_d_pow_ord : (W.d : ZMod W.N)⁻¹ ^ W.ord = 1 := by
  calc (W.d : ZMod W.N)⁻¹ ^ W.ord = (W.d : ZMod W.N)⁻¹ ^ W.ord * (W.d : ZMod W.N) ^ W.ord := by
        rw [W.d_pow_ord, mul_one]
    _ = 1 := by rw [← mul_pow, W.inv_mul_d, one_pow]

/-- `M_λ ^ L = 1`. -/
theorem Mu_pow_ord : W.Mu R (W.d : ZMod W.N)⁻¹ ^ W.ord = 1 := by
  rw [W.Mu_pow, W.inv_d_pow_ord]
  refine LinearMap.ext fun f => funext fun r => ?_
  simp only [Mu_apply, one_mul, one_apply_eq_self]

/-- The ordered product `(1 + X_c)(1 + X_{dc}) ⋯ (1 + X_{d^{t-1} c})`. -/
noncomputable def prodX (t : ℕ) : Module.End R (ZMod W.N → R) :=
  ((List.range t).map fun i => 1 + W.Xg R ((W.d : ZMod W.N) ^ i * W.c)).prod

theorem prodX_succ (t : ℕ) :
    W.prodX R (t + 1) = W.prodX R t * (1 + W.Xg R ((W.d : ZMod W.N) ^ t * W.c)) := by
  simp only [prodX, List.range_succ, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- `P^t = (1 + X_c)(1 + X_{dc}) ⋯ (1 + X_{d^{t-1} c}) M_λ^t` (moving every `M_λ` to the
right). -/
theorem P_pow_eq_prodX (t : ℕ) :
    W.P R ^ t = W.prodX R t * W.Mu R (W.d : ZMod W.N)⁻¹ ^ t := by
  induction t with
  | zero => simp [prodX]
  | succ t ih =>
    have key : W.Mu R (W.d : ZMod W.N)⁻¹ ^ t * (1 + W.Xg R W.c) =
        (1 + W.Xg R ((W.d : ZMod W.N) ^ t * W.c)) * W.Mu R (W.d : ZMod W.N)⁻¹ ^ t := by
      rw [mul_add, add_mul, mul_one, one_mul, W.Mu_pow_mul_Xg]
    rw [pow_succ, ih, W.P_eq_Xg_Mu, W.prodX_succ, pow_succ]
    calc W.prodX R t * W.Mu R (W.d : ZMod W.N)⁻¹ ^ t *
          ((1 + W.Xg R W.c) * W.Mu R (W.d : ZMod W.N)⁻¹)
        = W.prodX R t * (W.Mu R (W.d : ZMod W.N)⁻¹ ^ t * (1 + W.Xg R W.c)) *
          W.Mu R (W.d : ZMod W.N)⁻¹ := by simp only [mul_assoc]
      _ = _ := by rw [key]; simp only [mul_assoc]

/-- Eq. (2), first half: `P^L = (1 + X_c)(1 + X_{dc}) ⋯ (1 + X_{d^{L-1} c})`. -/
theorem P_pow_ord : W.P R ^ W.ord = W.prodX R W.ord := by
  rw [W.P_pow_eq_prodX, W.Mu_pow_ord, mul_one]

/-- Expansion of the ordered product: `∏_{t' < t} (1 + X_{d^{t'} c}) = ∑_{j ≤ t} Ψ_j(t)`. -/
theorem prodX_eq_sum_Psi (t : ℕ) :
    W.prodX R t = ∑ j ∈ range (t + 1), W.Psi R j t := by
  induction t with
  | zero => simp [prodX, Psi_zero_left]
  | succ t ih =>
    rw [W.prodX_succ, ih, mul_add, mul_one, sum_mul, sum_range_succ' _ (t + 1),
      W.Psi_zero_left]
    simp only [Psi_succ_succ, sum_add_distrib]
    rw [sum_range_succ' (fun j => W.Psi R j t), W.Psi_zero_left,
      sum_range_succ (fun j => W.Psi R (j + 1) t) t,
      W.Psi_eq_zero_of_lt R (t + 1) t (Nat.lt_succ_self t)]
    abel

/-- `P^t = (∑_{j ≤ t} Ψ_j(t)) M_λ^t`. -/
theorem P_pow_eq_sum_Psi (t : ℕ) :
    W.P R ^ t = (∑ j ∈ range (t + 1), W.Psi R j t) * W.Mu R (W.d : ZMod W.N)⁻¹ ^ t := by
  rw [W.P_pow_eq_prodX, W.prodX_eq_sum_Psi]

/-- Eq. (2), second half: `D = ∑_{j ≥ 1} Ψ_j(L)`. -/
theorem D_eq_sum_Psi : W.D R = ∑ j ∈ range W.ord, W.Psi R (j + 1) W.ord := by
  rw [D, W.P_pow_ord, W.prodX_eq_sum_Psi, sum_range_succ', W.Psi_zero_left,
    add_sub_cancel_right]

/-- The recursion `Ψ_l(t+1) = Ψ_l(t) + Ψ_{l-1}(t) X_{d^t c}`, iterated: eq. (3),
`Ψ_l(t + τ) - Ψ_l(t) = ∑_{t ≤ t' < t + τ} Ψ_{l-1}(t') X_{d^{t'} c}` (for `l ≥ 1`; here
`l = l' + 1`). -/
theorem Psi_telescope (l t τ : ℕ) :
    W.Psi R (l + 1) (t + τ) - W.Psi R (l + 1) t =
      ∑ t' ∈ Ico t (t + τ), W.Psi R l t' * W.Xg R ((W.d : ZMod W.N) ^ t' * W.c) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [← add_assoc, W.Psi_succ_succ, sum_range_succ, ← ih]
    abel

/-! #### Lemma 2.1 over an arbitrary commutative ring -/

theorem natCast_m_eq : ∃ m' : ℕ, (W.m : ZMod W.N) = (W.p : ZMod W.N) ^ W.e * m' := by
  obtain ⟨m', hm'⟩ := pow_capVal_dvd W.p W.a W.m
  exact ⟨m', by rw [e, ← Nat.cast_pow, ← Nat.cast_mul, ← hm']⟩

/-- Lemma 2.1, first claim: `X_γ (V_h) ⊆ V_{h-e}` (with `V_x = V_0` for `x ≤ 0`). -/
theorem Xg_mem_V {h : ℕ} (γ : ZMod W.N) {f : ZMod W.N → R} (hf : f ∈ W.V R h) :
    W.Xg R γ f ∈ W.V R (h - W.e) := by
  intro r t
  obtain ⟨m', hm'⟩ := W.natCast_m_eq
  have hk : W.e + (h - W.e) = h + (W.e + (h - W.e) - h) := by omega
  have e1 : (W.m : ZMod W.N) * (r + (W.p : ZMod W.N) ^ (h - W.e) * t) + γ =
      ((W.m : ZMod W.N) * r + γ) +
        (W.p : ZMod W.N) ^ h * ((W.p : ZMod W.N) ^ (W.e + (h - W.e) - h) * m' * t) := by
    rw [hm']
    have : (W.p : ZMod W.N) ^ W.e * (W.p : ZMod W.N) ^ (h - W.e) =
        (W.p : ZMod W.N) ^ h * (W.p : ZMod W.N) ^ (W.e + (h - W.e) - h) := by
      rw [← pow_add, ← pow_add, ← hk]
    linear_combination (m' * t : ZMod W.N) * this
  simp only [Xg_apply]
  rw [e1, hf]

/-- Lemma 2.1, third claim: `Ψ_j(t) (V_h) ⊆ V_{h - j e}`. -/
theorem Psi_mem_V : ∀ (j t h : ℕ) {f : ZMod W.N → R}, f ∈ W.V R h →
    W.Psi R j t f ∈ W.V R (h - j * W.e)
  | 0, t, h, f, hf => by rw [W.Psi_zero_left, one_apply_eq_self, zero_mul, Nat.sub_zero]; exact hf
  | l + 1, 0, h, f, _ => by rw [W.Psi_succ_zero]; exact Submodule.zero_mem _
  | l + 1, t + 1, h, f, hf => by
    rw [W.Psi_succ_succ, LinearMap.add_apply, mul_apply_eq_comp]
    refine Submodule.add_mem _ (Psi_mem_V (l + 1) t h hf) ?_
    have := Psi_mem_V l t (h - W.e) (W.Xg_mem_V R ((W.d : ZMod W.N) ^ t * W.c) hf)
    rwa [Nat.sub_sub, show W.e + l * W.e = (l + 1) * W.e by ring] at this

/-- Lemma 2.1, fourth claim: `D (V_h) ⊆ V_{h - e}`. -/
theorem D_mem_V {h : ℕ} {f : ZMod W.N → R} (hf : f ∈ W.V R h) : W.D R f ∈ W.V R (h - W.e) := by
  rw [W.D_eq_sum_Psi, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => W.V_mono R ?_ (W.Psi_mem_V R (j + 1) W.ord h hf)
  have : W.e ≤ (j + 1) * W.e := Nat.le_mul_of_pos_left _ (by omega)
  omega

end Ring


/-! ### The bridge to the Fourier side (over `ℂ`) -/

private theorem mem_of_mem_span_spaces {s : Set (ZMod W.N → ℂ)} (T : Module.End ℂ (ZMod W.N → ℂ))
    {M : Submodule ℂ (ZMod W.N → ℂ)} (h : ∀ x ∈ s, T x ∈ M) {f : ZMod W.N → ℂ}
    (hf : f ∈ Submodule.span ℂ s) : T f ∈ M :=
  (Submodule.span_le (p := M.comap T)).mpr h hf

/-- `X_γ χ_θ = e(θ γ) χ_{m θ}`. -/
theorem Xg_chi (γ θ : ZMod W.N) :
    W.Xg ℂ γ (W.chi θ) = W.ee (θ * γ) • W.chi ((W.m : ZMod W.N) * θ) := by
  funext r
  simp only [Xg_apply, chi_apply, Pi.smul_apply, smul_eq_mul]
  rw [← W.ee_add]
  congr 1
  ring

theorem v_p_pow {h : ℕ} (hh : h ≤ W.a) : W.v ((W.p : ZMod W.N) ^ h) = h := by
  rw [W.v_pow, W.v_p, mul_one]
  exact min_eq_right hh

theorem mul_p_pow_eq_zero_iff {h : ℕ} (hh : h ≤ W.a) (θ : ZMod W.N) :
    θ * (W.p : ZMod W.N) ^ h = 0 ↔ W.a - h ≤ W.v θ := by
  rw [W.mul_eq_zero_iff, W.v_p_pow hh]
  omega

/-- A character lies in `V_h` iff `v(θ) ≥ a - h`. -/
theorem chi_mem_V_iff {h : ℕ} (hh : h ≤ W.a) (θ : ZMod W.N) :
    W.chi θ ∈ W.V ℂ h ↔ W.a - h ≤ W.v θ := by
  rw [← W.mul_p_pow_eq_zero_iff hh]
  constructor
  · intro hθ
    have h1 := hθ 0 1
    simp only [chi_apply, zero_add, mul_one, mul_zero, ee_zero] at h1
    exact (W.ee_eq_one_iff _).mp h1
  · intro hθ r t
    simp only [chi_apply]
    rw [mul_add, ← mul_assoc, hθ, zero_mul, add_zero]

/-- The averaging projection `f ↦ N⁻¹ ∑_t f(r + p^h t)` onto `V_h`. -/
private noncomputable def avgV (h : ℕ) : Module.End ℂ (ZMod W.N → ℂ) where
  toFun f r := (W.N : ℂ)⁻¹ * ∑ t : ZMod W.N, f (r + (W.p : ZMod W.N) ^ h * t)
  map_add' f g := by
    funext r
    simp only [Pi.add_apply, sum_add_distrib, mul_add]
  map_smul' k f := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private theorem avgV_of_mem {h : ℕ} {f : ZMod W.N → ℂ} (hf : f ∈ W.V ℂ h) : W.avgV h f = f := by
  funext r
  change (W.N : ℂ)⁻¹ * ∑ t : ZMod W.N, f (r + (W.p : ZMod W.N) ^ h * t) = f r
  simp only [hf r, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (NeZero.ne W.N)), one_mul]

private theorem avgV_chi (h : ℕ) (θ : ZMod W.N) :
    W.avgV h (W.chi θ) = if θ * (W.p : ZMod W.N) ^ h = 0 then W.chi θ else 0 := by
  funext r
  change (W.N : ℂ)⁻¹ * ∑ t : ZMod W.N, W.ee (θ * (r + (W.p : ZMod W.N) ^ h * t)) = _
  have hs : ∑ t : ZMod W.N, W.ee (θ * (r + (W.p : ZMod W.N) ^ h * t)) =
      W.ee (θ * r) * ∑ t : ZMod W.N, W.ee (t * (θ * (W.p : ZMod W.N) ^ h)) := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← W.ee_add]
    congr 1
    ring
  rw [hs]
  have hsum := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := W.N)) (θ * (W.p : ZMod W.N) ^ h)
    (ZMod.isPrimitive_stdAddChar W.N)
  change ∑ t : ZMod W.N, W.ee (t * (θ * (W.p : ZMod W.N) ^ h)) = _ at hsum
  rw [hsum]
  have hN : (W.N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne W.N
  split_ifs
  · rw [ZMod.card, chi_apply]
    field_simp
  · simp

/-- The bridge between the two descriptions of the levels: for `h ≤ a`,
`V_h ⊗ ℂ = span {χ_θ : v(θ) ≥ a - h}`. -/
theorem V_eq_Wv {h : ℕ} (hh : h ≤ W.a) : W.V ℂ h = W.Wv (W.a - h) := by
  apply le_antisymm
  · intro f hf
    rw [← W.avgV_of_mem hf]
    have hf0 : f ∈ W.Wv 0 := by rw [W.Wv_zero]; exact Submodule.mem_top
    refine W.map_Wv _ (fun θ _ => ?_) hf0
    rw [W.avgV_chi]
    split_ifs with hθ
    · exact W.chi_mem_Wv ((W.mul_p_pow_eq_zero_iff hh θ).mp hθ)
    · exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact (W.chi_mem_V_iff hh θ).mpr hθ

theorem S_chi (h : ℕ) (θ : ZMod W.N) :
    W.S ℂ h (W.chi θ) =
      (∑ β ∈ range W.p, W.ee (θ * (W.p : ZMod W.N) ^ (h - 1)) ^ β) • W.chi θ := by
  funext r
  simp only [S_apply, chi_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  refine sum_congr rfl fun β _ => ?_
  rw [← W.ee_natCast_mul, ← W.ee_add]
  congr 1
  ring

/-- A geometric sum of a nontrivial `p`-th root of unity vanishes. -/
theorem sum_ee_pow_eq_zero {z : ZMod W.N} (hz : z ≠ 0) (hpz : (W.p : ZMod W.N) * z = 0) :
    ∑ β ∈ range W.p, W.ee z ^ β = 0 := by
  have hζ1 : W.ee z ≠ 1 := fun h => hz ((W.ee_eq_one_iff _).mp h)
  have hζp : W.ee z ^ W.p = 1 := by rw [← W.ee_natCast_mul, hpz, W.ee_zero]
  have hgeo := mul_geom_sum (W.ee z) W.p
  rw [hζp, sub_self] at hgeo
  exact (mul_eq_zero.mp hgeo).resolve_left (sub_ne_zero.mpr hζ1)

theorem S_chi_eq_zero {h : ℕ} (h1 : 1 ≤ h) (hh : h ≤ W.a) {θ : ZMod W.N}
    (hθ : W.v θ = W.a - h) : W.S ℂ h (W.chi θ) = 0 := by
  rw [W.S_chi, W.sum_ee_pow_eq_zero, zero_smul]
  · rw [Ne, W.mul_p_pow_eq_zero_iff (by omega)]
    omega
  · have : (W.p : ZMod W.N) * (θ * (W.p : ZMod W.N) ^ (h - 1)) = θ * (W.p : ZMod W.N) ^ h := by
      rw [show h = h - 1 + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
    rw [this, W.mul_p_pow_eq_zero_iff hh]
    omega

theorem S_chi_eq_smul {h : ℕ} (hh : h ≤ W.a) {θ : ZMod W.N} (hθ : W.a - h < W.v θ) :
    W.S ℂ h (W.chi θ) = (W.p : ℂ) • W.chi θ := by
  rw [W.S_chi, (W.mul_p_pow_eq_zero_iff (by omega) θ).mpr (by omega), W.ee_zero]
  simp

/-- On `V_{h-1}` the fibre sum is multiplication by `p` (so `p⁻¹ S_h` is the identity there). -/
theorem S_of_mem_V_pred (R : Type*) [CommRing R] {h : ℕ} {g : ZMod W.N → R}
    (hg : g ∈ W.V R (h - 1)) : W.S R h g = (W.p : R) • g := by
  funext r
  simp only [S_apply, mul_comm _ ((W.p : ZMod W.N) ^ (h - 1)), hg r, sum_const, card_range,
    nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]

/-- `S_h` maps `V_h` into `V_{h-1}`; with `S_of_mem_V_pred`, `p⁻¹ S_h` is a projection of `V_h`
onto `V_{h-1}` (the claim preceding eq. (1)). -/
theorem S_mem_V_pred {h : ℕ} (hh : h ≤ W.a) {g : ZMod W.N → ℂ} (hg : g ∈ W.V ℂ h) :
    W.S ℂ h g ∈ W.V ℂ (h - 1) := by
  rw [W.V_eq_Wv hh] at hg
  rw [W.V_eq_Wv (by omega)]
  refine W.map_Wv _ (fun θ hθ => ?_) hg
  rcases eq_or_lt_of_le hθ with hθ' | hθ'
  · rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0
      rw [W.S_chi, (W.mul_p_pow_eq_zero_iff (Nat.zero_le _) θ).mpr (by omega), W.ee_zero]
      exact Submodule.smul_mem _ _ (W.chi_mem_Wv (by omega))
    · rw [W.S_chi_eq_zero h0 hh hθ'.symm]
      exact Submodule.zero_mem _
  · rw [W.S_chi_eq_smul hh hθ']
    exact Submodule.smul_mem _ _ (W.chi_mem_Wv (by omega))

/-- `F_h ⊗ ℂ = span {χ_θ : v(θ) = a - h}` for `1 ≤ h ≤ a`. -/
theorem F_eq_span {h : ℕ} (h1 : 1 ≤ h) (hh : h ≤ W.a) :
    W.F ℂ h = Submodule.span ℂ (W.chi '' {θ | W.v θ = W.a - h}) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨hgV, hgS⟩ := (W.mem_F ℂ).mp hg
    set Q : Module.End ℂ (ZMod W.N → ℂ) := 1 - (W.p : ℂ)⁻¹ • W.S ℂ h with hQ
    have hQg : Q g = g := by
      rw [hQ, LinearMap.sub_apply, LinearMap.smul_apply, hgS, smul_zero, sub_zero,
        one_apply_eq_self]
    rw [← hQg]
    rw [W.V_eq_Wv hh] at hgV
    refine W.mem_of_mem_span_spaces Q ?_ hgV
    rintro _ ⟨θ, hθ, rfl⟩
    rcases eq_or_lt_of_le (show W.a - h ≤ W.v θ from hθ) with hθ' | hθ'
    · rw [hQ, LinearMap.sub_apply, LinearMap.smul_apply, W.S_chi_eq_zero h1 hh hθ'.symm,
        smul_zero, sub_zero, one_apply_eq_self]
      exact Submodule.subset_span ⟨θ, hθ'.symm, rfl⟩
    · rw [hQ, LinearMap.sub_apply, LinearMap.smul_apply, W.S_chi_eq_smul hh hθ', smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast W.prime.ne_zero), one_smul, one_apply_eq_self,
        sub_self]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨(W.chi_mem_V_iff hh θ).mpr (le_of_eq hθ.symm), W.S_chi_eq_zero h1 hh hθ⟩


/-- The operators `Ψ_l(t)` on characters: `Ψ_l(t) χ_θ = C(t, l, θ) χ_{m^l θ}`, where `C = Cw 1 1`
are the coefficients of the Fourier-side proof (`Fourier.lean`). -/
theorem Psi_chi : ∀ (l t : ℕ) (θ : ZMod W.N),
    W.Psi ℂ l t (W.chi θ) = W.Cw 1 1 t l θ • W.chi ((W.m : ZMod W.N) ^ l * θ)
  | 0, t, θ => by rw [W.Psi_zero_left, W.Cw_zero_right]; simp
  | l + 1, 0, θ => by rw [W.Psi_succ_zero]; simp [Cw]
  | l + 1, t + 1, θ => by
    rw [W.Psi_succ_succ, LinearMap.add_apply, mul_apply_eq_comp, Psi_chi (l + 1) t θ, W.Xg_chi,
      map_smul, Psi_chi l t _, W.Cu_succ, add_smul, smul_smul, pow_succ, mul_assoc,
      show θ * ((W.d : ZMod W.N) ^ t * W.c) = θ * W.c * (W.d : ZMod W.N) ^ t by ring]

/-! ### Theorem 3.3 (level drop) -/

theorem D_eq_Tw : W.D ℂ = W.Tw 1 1 W.ord := by
  simp [D, Tw, P]

/-- `ν(h) = max(0, min(h, w + s) - e)`; the `max 0` is the truncated subtraction of `ℕ`. Here
`W.w = min(w, a)`; for `h ≤ a` this does not change `min(h, w + s)`. -/
noncomputable def nu (h : ℕ) : ℕ := min h (W.w + W.s) - W.e

/-- Theorem 3.3 (level drop), first claim: `D (V_h) ⊆ V_{ν(h)}` with
`ν(h) = max(0, min(h, w + s) - e)`. The paper states it for `0 ≤ h ≤ a`; it holds for every `h`
(for `h ≥ a`, `V_h` is the whole space). With the capped `W.w = min(w, a)` the value of
`min(h, w + s)` is unchanged for `h ≤ a`. -/
theorem level_drop (hL : W.LTE ∨ W.s = W.a) (h : ℕ) {f : ZMod W.N → ℂ} (hf : f ∈ W.V ℂ h) :
    W.D ℂ f ∈ W.V ℂ (W.nu h) := by
  have hf0 : f ∈ W.V ℂ (min h W.a) := by
    rcases le_total h W.a with hh | hh
    · rwa [min_eq_left hh]
    · rw [min_eq_right hh, W.V_a]; exact Submodule.mem_top
  refine W.V_mono ℂ (show W.nu (min h W.a) ≤ W.nu h by unfold nu; omega) ?_
  have hn : W.nu (min h W.a) ≤ W.a := by have := W.e_le; unfold nu; omega
  rw [W.V_eq_Wv (min_le_right _ _)] at hf0
  rw [W.V_eq_Wv hn, W.D_eq_Tw]
  refine W.map_Wv _ (fun θ hθ => W.Wv_anti ?_ (W.D_chi_mem hL 1 1 θ)) hf0
  have ha' : W.a' = min W.a (W.w + W.s) := rfl
  have := W.v_le θ
  unfold nu
  omega

/-- Iterating the level drop: `D^k (F) ⊆ V_{a' - k e}` for `k ≥ 1`, with `a' = min(a, w + s)`. -/
theorem D_pow_mem_V (hL : W.LTE ∨ W.s = W.a) (f : ZMod W.N → ℂ) :
    ∀ k, 1 ≤ k → (W.D ℂ ^ k) f ∈ W.V ℂ (W.a' - k * W.e) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one]
    have := W.level_drop hL W.a (by rw [W.V_a]; exact Submodule.mem_top (x := f))
    have ha' : W.a' = min W.a (W.w + W.s) := rfl
    rwa [one_mul, ha', ← nu]
  | succ k _ ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine W.V_mono ℂ ?_ (W.level_drop hL _ ih)
    unfold nu
    rw [Nat.succ_mul]
    omega

/-- Theorem 3.3, second claim: `D^κ (F) ⊆ V_0`. -/
theorem D_pow_kappa_mem_V_zero (hL : W.LTE ∨ W.s = W.a) (f : ZMod W.N → ℂ) :
    (W.D ℂ ^ W.kappa) f ∈ W.V ℂ 0 := by
  have h := W.D_pow_mem_V hL f W.kappa W.one_le_kappa
  rwa [Nat.sub_eq_zero_of_le W.le_kappa_mul] at h

/-- Theorem 3.3, third claim: `(P - 2) D^κ = 0`. -/
theorem P_sub_two_mul_D_pow_kappa (hL : W.LTE ∨ W.s = W.a) :
    (W.P ℂ - 2) * W.D ℂ ^ W.kappa = 0 := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨z, hz⟩ := (W.mem_V_zero ℂ).mp (W.D_pow_kappa_mem_V_zero hL f)
  rw [mul_apply_eq_comp, hz]
  funext r
  simp [P, two_mul]

/-! ### Eq. (1) and the second half of Lemma 2.1 (over `ℂ`) -/

/-- Eq. (1): `V_h = V_{h-1} ⊕ F_h` for `1 ≤ h ≤ a`: the two spaces together span `V_h` ... -/
theorem V_pred_sup_F {h : ℕ} (h1 : 1 ≤ h) (hh : h ≤ W.a) : W.V ℂ (h - 1) ⊔ W.F ℂ h = W.V ℂ h := by
  apply le_antisymm
  · exact sup_le (W.V_mono ℂ (Nat.sub_le _ _)) inf_le_left
  · rw [W.V_eq_Wv hh]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨θ, hθ, rfl⟩
    rcases eq_or_lt_of_le (show W.a - h ≤ W.v θ from hθ) with hθ' | hθ'
    · exact Submodule.mem_sup_right (by
        rw [W.F_eq_span h1 hh]; exact Submodule.subset_span ⟨θ, hθ'.symm, rfl⟩)
    · exact Submodule.mem_sup_left ((W.chi_mem_V_iff (by omega) θ).mpr (by omega))

/-- ... and they meet in `0` (this half holds for every `h`). -/
theorem V_pred_inf_F (h : ℕ) : W.V ℂ (h - 1) ⊓ W.F ℂ h = ⊥ := by
  refine eq_bot_iff.mpr fun f hf => ?_
  obtain ⟨hV, hF⟩ := hf
  obtain ⟨-, hS⟩ := (W.mem_F ℂ).mp hF
  rw [W.S_of_mem_V_pred ℂ hV] at hS
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.mp hS).resolve_left (by exact_mod_cast W.prime.ne_zero)

/-- Eq. (1): `V_h = V_{h-1} ⊕ F_h` for `1 ≤ h ≤ a`, as complementary subspaces of `V_h`. -/
theorem V_eq_V_pred_oplus_F {h : ℕ} (h1 : 1 ≤ h) (hh : h ≤ W.a) :
    W.V ℂ (h - 1) ⊔ W.F ℂ h = W.V ℂ h ∧ Disjoint (W.V ℂ (h - 1)) (W.F ℂ h) :=
  ⟨W.V_pred_sup_F h1 hh, disjoint_iff.mpr (W.V_pred_inf_F h)⟩

/-- The summands of the second form of eq. (1): `V_0` for `i = 0` and `F_i` for `i ≥ 1`. -/
noncomputable def levelPiece (i : ℕ) : Submodule ℂ (ZMod W.N → ℂ) :=
  if i = 0 then W.V ℂ 0 else W.F ℂ i

theorem levelPiece_eq_span {i : ℕ} (hi : i ≤ W.a) :
    W.levelPiece i = Submodule.span ℂ (W.chi '' {θ | W.v θ = W.a - i}) := by
  unfold levelPiece
  split_ifs with h0
  · subst h0
    rw [W.V_eq_Wv (Nat.zero_le _), Wv]
    congr
    ext θ
    have := W.v_le θ
    change W.a - 0 ≤ W.v θ ↔ W.v θ = W.a - 0
    omega
  · exact W.F_eq_span (by omega) hi

theorem levelPiece_le {i h : ℕ} (hi : i ≤ h) : W.levelPiece i ≤ W.V ℂ h := by
  unfold levelPiece
  split_ifs
  · exact W.V_mono ℂ (Nat.zero_le _)
  · exact inf_le_left.trans (W.V_mono ℂ hi)

/-- Eq. (1), second form: `V_h = V_0 ⊕ F_1 ⊕ ⋯ ⊕ F_h` for `h ≤ a`; the summands span `V_h` ... -/
theorem iSup_levelPiece {h : ℕ} (hh : h ≤ W.a) :
    ⨆ i : Fin (h + 1), W.levelPiece i = W.V ℂ h := by
  apply le_antisymm
  · exact iSup_le fun i => W.levelPiece_le (by omega)
  · rw [W.V_eq_Wv hh]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ' : W.a - h ≤ W.v θ := hθ
    have hv := W.v_le θ
    refine le_iSup (fun i : Fin (h + 1) => W.levelPiece i) ⟨W.a - W.v θ, by omega⟩ ?_
    rw [W.levelPiece_eq_span (by omega)]
    exact Submodule.subset_span ⟨θ, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩

/-- ... and are independent. -/
theorem iSupIndep_levelPiece {h : ℕ} (hh : h ≤ W.a) :
    iSupIndep fun i : Fin (h + 1) => W.levelPiece i := by
  intro i
  have hle : ⨆ (j : Fin (h + 1)) (_ : j ≠ i), W.levelPiece j ≤
      Submodule.span ℂ (W.chi '' {θ | W.v θ ≠ W.a - i}) := by
    refine iSup₂_le fun j hj => ?_
    rw [W.levelPiece_eq_span (by omega)]
    refine Submodule.span_mono (Set.image_mono fun θ hθ => ?_)
    simp only [Set.mem_ofPred_eq] at hθ ⊢
    intro h'
    exact hj (Fin.ext (by omega))
  refine Disjoint.mono_right hle ?_
  show Disjoint (W.levelPiece i) _
  rw [W.levelPiece_eq_span (by omega)]
  refine W.linearIndependent_chi.disjoint_span_image ?_
  exact Set.disjoint_left.mpr fun θ h1 h2 => h2 h1

/-- Lemma 2.1, second claim: if `e < h ≤ a` then `X_γ (F_h) ⊆ F_{h-e}`. -/
theorem Xg_mem_F {h : ℕ} (he : W.e < h) (hh : h ≤ W.a) (γ : ZMod W.N) {g : ZMod W.N → ℂ}
    (hg : g ∈ W.F ℂ h) : W.Xg ℂ γ g ∈ W.F ℂ (h - W.e) := by
  rw [W.F_eq_span (by omega) hh] at hg
  rw [W.F_eq_span (by omega) (by omega)]
  refine W.mem_of_mem_span_spaces _ ?_ hg
  rintro _ ⟨θ, hθ, rfl⟩
  rw [W.Xg_chi]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  have h2 : W.v ((W.m : ZMod W.N) * θ) = min W.a (W.e + W.v θ) := by rw [W.v_mul, W.v_m]
  change W.v ((W.m : ZMod W.N) * θ) = W.a - (h - W.e)
  rw [h2, show W.v θ = W.a - h from hθ]
  omega


/-! ### Lemma 3.1 (fibre sweep) and Lemma 3.2 (periodicity) -/

/-- Under `LTE`, for `w < b ≤ a` the element `d^{L_{b-1}} - 1` has valuation exactly `b - 1`. -/
theorem v_d_pow_L_pred_sub_one (hL : W.LTE) {b : ℕ} (hwb : W.w < b) (hb : b ≤ W.a) :
    W.v ((W.d : ZMod W.N) ^ W.L (b - 1) - 1) = b - 1 := by
  have hLb : W.L b = W.L (b - 1) * W.p := by rw [hL _ hwb hb, mul_comm]
  have hτ := W.L_pos (b - 1)
  have hlo : b - 1 ≤ W.v ((W.d : ZMod W.N) ^ W.L (b - 1) - 1) :=
    (W.L_dvd_iff (by omega) _).mp dvd_rfl
  have hhi : ¬ b ≤ W.v ((W.d : ZMod W.N) ^ W.L (b - 1) - 1) := by
    intro hle
    have hdvd := (W.L_dvd_iff hb _).mpr hle
    rw [hLb] at hdvd
    have h1 := Nat.le_of_dvd hτ hdvd
    have h2 := Nat.mul_le_mul_left (W.L (b - 1)) W.prime.two_le
    omega
  omega

/-- Lemma 3.1 (fibre sweep). Let `1 ≤ h ≤ a` with `b = h - s ≥ w + 1` and `τ₀ = L_{b-1}`. For
`g ∈ F_h` and `t₀ ≥ 0`, `∑_{i<p} X_{d^{t₀ + i τ₀} c} g = 0`. The hypothesis `LTE` is what the
oddness of `p` provides. With the capped `W.w = min(w, a)` the hypothesis `b ≥ w + 1` is
unchanged, since `b ≤ a`. -/
theorem fibre_sweep (hL : W.LTE) {h : ℕ} (h1 : 1 ≤ h) (hh : h ≤ W.a) (hb : W.w + 1 ≤ h - W.s)
    {g : ZMod W.N → ℂ} (hg : g ∈ W.F ℂ h) (t₀ : ℕ) :
    ∑ i ∈ range W.p, W.Xg ℂ ((W.d : ZMod W.N) ^ (t₀ + i * W.L (h - W.s - 1)) * W.c) g = 0 := by
  rw [← LinearMap.sum_apply]
  rw [W.F_eq_span h1 hh] at hg
  refine (Submodule.mem_bot ℂ).mp (W.mem_of_mem_span_spaces _ ?_ hg)
  rintro _ ⟨θ, hθ, rfl⟩
  have hθ' : W.v θ = W.a - h := hθ
  rw [LinearMap.sum_apply, Submodule.mem_bot]
  simp only [Xg_chi]
  rw [← sum_smul]
  have hw := W.one_le_w
  have hvz : W.v (θ * W.c * (W.d : ZMod W.N) ^ t₀) = W.a - (h - W.s) := by
    rw [W.v_mul, W.v_mul, W.v_c, W.v_of_isUnit (W.isUnit_d_pow _)]
    omega
  have hvx := W.v_d_pow_L_pred_sub_one hL (b := h - W.s) (by omega) (by omega)
  have hsw := W.sweep (θ * W.c * (W.d : ZMod W.N) ^ t₀) (W.L (h - W.s - 1))
    (by rw [hvz, hvx]; omega) (by rw [hvz, hvx]; omega) (by rw [hvz, hvx]; omega)
  have hsum : ∑ i ∈ range W.p,
      W.ee (θ * ((W.d : ZMod W.N) ^ (t₀ + i * W.L (h - W.s - 1)) * W.c)) =
      ∑ i ∈ range W.p,
        W.ee (θ * W.c * (W.d : ZMod W.N) ^ t₀ * (W.d : ZMod W.N) ^ (W.L (h - W.s - 1) * i)) := by
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ring
  rw [hsum, hsw, zero_smul]

private theorem periodic_mul_spaces {α : Type*} {f : ℕ → α} {P : ℕ} (h : ∀ t, f (t + P) = f t) :
    ∀ (n t : ℕ), f (t + P * n) = f t
  | 0, t => by simp
  | n + 1, t => by rw [Nat.mul_succ, ← add_assoc, h, periodic_mul_spaces h n t]

private theorem sum_range_mul_spaces {M : Type*} [AddCommMonoid M] (g : ℕ → M) (τ : ℕ) :
    ∀ n : ℕ, ∑ j ∈ range (τ * n), g j = ∑ i ∈ range n, ∑ σ ∈ range τ, g (τ * i + σ)
  | 0 => by simp
  | n + 1 => by rw [Nat.mul_succ, sum_range_add, sum_range_mul_spaces g τ n, sum_range_succ]

/-- The inductive step of Lemma 3.2: if `Ψ_l(·) X_γ g` has period `τ₀ = L_{b-1}` for every `γ`,
then `Ψ_{l+1}(·) g` has period `L_b = p τ₀`, where `b = h - s`. -/
theorem periodicity_step (hL : W.LTE) {l h : ℕ} (h1 : 1 ≤ h) (hh : h ≤ W.a)
    (hb : W.w + 1 ≤ h - W.s) {g : ZMod W.N → ℂ} (hg : g ∈ W.F ℂ h)
    (hin : ∀ (γ : ZMod W.N) (t' i : ℕ),
      W.Psi ℂ l (t' + W.L (h - W.s - 1) * i) (W.Xg ℂ γ g) = W.Psi ℂ l t' (W.Xg ℂ γ g))
    (t : ℕ) : W.Psi ℂ (l + 1) (t + W.L (h - W.s)) g = W.Psi ℂ (l + 1) t g := by
  have hLb : W.L (h - W.s) = W.L (h - W.s - 1) * W.p := by
    rw [hL _ (by omega) (by omega), mul_comm]
  rw [← sub_eq_zero, ← LinearMap.sub_apply, W.Psi_telescope, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left, hLb, LinearMap.sum_apply, sum_range_mul_spaces, sum_comm]
  refine sum_eq_zero fun σ _ => ?_
  have hterm : ∀ i ∈ range W.p,
      (W.Psi ℂ l (t + (W.L (h - W.s - 1) * i + σ)) *
        W.Xg ℂ ((W.d : ZMod W.N) ^ (t + (W.L (h - W.s - 1) * i + σ)) * W.c)) g =
      W.Psi ℂ l (t + σ)
        (W.Xg ℂ ((W.d : ZMod W.N) ^ ((t + σ) + i * W.L (h - W.s - 1)) * W.c) g) := by
    intro i _
    have e1 : t + (W.L (h - W.s - 1) * i + σ) = (t + σ) + W.L (h - W.s - 1) * i := by ring
    have e2 : t + σ + i * W.L (h - W.s - 1) = (t + σ) + W.L (h - W.s - 1) * i := by ring
    rw [mul_apply_eq_comp, e1, e2, hin]
  rw [sum_congr rfl hterm, ← map_sum, W.fibre_sweep hL h1 hh hb hg, map_zero]

theorem periodicity_aux (hL : W.LTE) : ∀ (l h : ℕ), 1 ≤ h → h ≤ W.a →
    W.w + 1 ≤ h - W.s - l * W.e → ∀ g ∈ W.F ℂ h, ∀ t,
      W.Psi ℂ (l + 1) (t + W.L (h - W.s)) g = W.Psi ℂ (l + 1) t g := by
  intro l
  induction l with
  | zero =>
    intro h h1 hh hb g hg t
    exact (W.periodicity_step hL h1 hh (by simpa using hb) hg
      (fun γ t' i => by rw [W.Psi_zero_left, W.Psi_zero_left]) t)
  | succ l ih =>
    intro h h1 hh hb g hg t
    have he := W.one_le_e
    have hw := W.one_le_w
    rw [Nat.succ_mul] at hb
    refine W.periodicity_step hL h1 hh (by omega) hg (fun γ t' i => ?_) t
    have hXg := W.Xg_mem_F (by omega) hh γ hg
    have hper := ih (h - W.e) (by omega) (by omega) (by omega) _ hXg
    obtain ⟨q, hq⟩ := W.L_dvd_L (show h - W.e - W.s ≤ h - W.s - 1 by omega)
    rw [hq, mul_assoc]
    exact periodic_mul_spaces (f := fun t => W.Psi ℂ (l + 1) t (W.Xg ℂ γ g))
      (fun t => hper t) (q * i) t'

/-- Lemma 3.2 (periodicity). If `l ≥ 1`, `1 ≤ h ≤ a` and `h - s - (l - 1) e ≥ w + 1`, then
`Ψ_l(t + L_{h-s}) g = Ψ_l(t) g` for all `g ∈ F_h` and `t ≥ 0`. The hypothesis `LTE` is what the
oddness of `p` provides. The truncated subtractions of `ℕ` are harmless here because
`w + 1 ≥ 2`, and the capped `W.w = min(w, a)` gives the same hypothesis since `h - s ≤ a`. -/
theorem periodicity (hL : W.LTE) {l h : ℕ} (hl : 1 ≤ l) (h1 : 1 ≤ h) (hh : h ≤ W.a)
    (hb : W.w + 1 ≤ h - W.s - (l - 1) * W.e) {g : ZMod W.N → ℂ} (hg : g ∈ W.F ℂ h) (t : ℕ) :
    W.Psi ℂ l (t + W.L (h - W.s)) g = W.Psi ℂ l t g := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  exact W.periodicity_aux hL l h h1 hh (by simpa using hb) g hg t

/-- The remark after Lemma 3.2: `Ψ_j(L) g = 0` whenever `j ≥ 1`, `1 ≤ h ≤ a`, `g ∈ F_h` and
`h - s - (j - 1) e ≥ w + 1`. -/
theorem Psi_ord_eq_zero (hL : W.LTE) {j h : ℕ} (hj : 1 ≤ j) (h1 : 1 ≤ h) (hh : h ≤ W.a)
    (hb : W.w + 1 ≤ h - W.s - (j - 1) * W.e) {g : ZMod W.N → ℂ} (hg : g ∈ W.F ℂ h) :
    W.Psi ℂ j W.ord g = 0 := by
  obtain ⟨q, hq⟩ := W.L_dvd_L (show h - W.s ≤ W.a by omega)
  have hper := periodic_mul_spaces (f := fun t => W.Psi ℂ j t g)
    (fun t => W.periodicity hL hj h1 hh hb hg t) q 0
  simp only [zero_add] at hper
  rw [ord, hq, hper]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [W.Psi_succ_zero, LinearMap.zero_apply]

end Walk

end AffineWalk
