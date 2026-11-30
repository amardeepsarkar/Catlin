import Catlin.C87.W7bc.ConstantOrder

set_option autoImplicit false

open Catlin

namespace Catlin.C87

private noncomputable def trackedCast {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P₁ P₂ : W7b.ConstPackage} {p₁ p₂ v₁ v₂ : ℕ}
    (hP : P₁ = P₂) (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : W7b.Tracked R S_pt P₁ p₁ v₁) : W7b.Tracked R S_pt P₂ p₂ v₂ := by
  subst hP; subst hp; subst hv; exact sys

@[simp] private theorem trackedCast_ψ {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P₁ P₂ : W7b.ConstPackage} {p₁ p₂ v₁ v₂ : ℕ}
    (hP : P₁ = P₂) (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : W7b.Tracked R S_pt P₁ p₁ v₁) :
    (trackedCast hP hp hv sys).ψ = sys.ψ := by
  subst hP; subst hp; subst hv; rfl

@[simp] private theorem trackedCast_rSys {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P₁ P₂ : W7b.ConstPackage} {p₁ p₂ v₁ v₂ : ℕ}
    (hP : P₁ = P₂) (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : W7b.Tracked R S_pt P₁ p₁ v₁) :
    (trackedCast hP hp hv sys).rSys = sys.rSys := by
  subst hP; subst hp; subst hv; rfl

@[simp] private theorem trackedCast_Pi {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P₁ P₂ : W7b.ConstPackage} {p₁ p₂ v₁ v₂ : ℕ}
    (hP : P₁ = P₂) (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : W7b.Tracked R S_pt P₁ p₁ v₁) :
    (trackedCast hP hp hv sys).Pi = sys.Pi := by
  subst hP; subst hp; subst hv; rfl

@[simp] private theorem trackedCast_Λ {n : ℕ} {R : ℝ} {S_pt : StandingData n}
    {P₁ P₂ : W7b.ConstPackage} {p₁ p₂ v₁ v₂ : ℕ}
    (hP : P₁ = P₂) (hp : p₁ = p₂) (hv : v₁ = v₂)
    (sys : W7b.Tracked R S_pt P₁ p₁ v₁) :
    (trackedCast hP hp hv sys).Λ = sys.Λ := by
  subst hP; subst hp; subst hv; rfl

private theorem tw2_congr_params {n N T g μ₁ μ₂ : ℕ}
    {Ctow C_E_star κ_star : ℝ} {Λ₁ Λ₂ : _root_.List ℝ}
    {ψc₁ ψc₂ ψn₁ ψn₂ H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv : Cn n → Cn n} {γ κ : ℝ}
    (htw2 : W7b.IsTowerLinkTW2 N T g μ₁ Ctow C_E_star κ_star Λ₁
      ψc₁ ψn₁ H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ)
    (hμ : μ₁ = μ₂) (hΛ : Λ₁ = Λ₂) (hψc : ψc₁ = ψc₂) (hψn : ψn₁ = ψn₂) :
    W7b.IsTowerLinkTW2 N T g μ₂ Ctow C_E_star κ_star Λ₂
      ψc₂ ψn₂ H E E_inv Θ_L Θ_L_inv Θ_R Θ_R_inv γ κ := by
  subst hμ; subst hΛ; subst hψc; subst hψn; exact htw2

private theorem tw3_congr_params {n : ℕ} {R : ℝ} {p₁ p₂ μ₁ μ₂ : ℕ}
    {Λ₁ Λ₂ : _root_.List ℝ}
    {rc₁ rc₂ rn₁ rn₂ : Fin n → Cn n → ℝ}
    {Pic₁ Pic₂ Pin₁ Pin₂ : ℝ} {H : Cn n → Cn n} {γ κ : ℝ}
    (htw3 : W7b.IsTowerLinkTW3 R p₁ μ₁ Λ₁ rc₁ rn₁ Pic₁ Pin₁ H γ κ)
    (hp : p₁ = p₂) (hμ : μ₁ = μ₂) (hΛ : Λ₁ = Λ₂)
    (hrc : rc₁ = rc₂) (hrn : rn₁ = rn₂) (hpc : Pic₁ = Pic₂) (hpn : Pin₁ = Pin₂) :
    W7b.IsTowerLinkTW3 R p₂ μ₂ Λ₂ rc₂ rn₂ Pic₂ Pin₂ H γ κ := by
  subst hp; subst hμ; subst hΛ; subst hrc; subst hrn; subst hpc; subst hpn; exact htw3

private theorem tw4_congr_params {n : ℕ} {S_pt : StandingData n}
    {Λ₁ Λ₂ : _root_.List ℝ} {ln₁ ln₂ lp γ : ℝ}
    (htw4 : W7b.IsTowerLinkTW4 S_pt Λ₁ ln₁ lp γ)
    (hΛ : Λ₁ = Λ₂) (hln : ln₁ = ln₂) :
    W7b.IsTowerLinkTW4 S_pt Λ₂ ln₂ lp γ := by
  subst hΛ; subst hln; exact htw4

/-- Intermediate rebuilt boundary-system chain `(ℬ_1(z'), …, ℬ_k(z'))` (`1 ≤ v ≤ k ≤ d`) used in
Steps 6–9 of `thm81`: tracks each level's exact package `F_{7.3}^{∘ (m + 1 - v)}(F_ren(K^*(g)))`
together with retained data for `μ ≤ v` and `ExtStepCoreOut` witnesses for `μ ≥ v`. -/
private structure RebuiltChain {n : ℕ} {S : W7b.standing n} (ord : W7b.constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    {z₀' : Cn n} (hz₀V : z₀' ∈ ord.V) (hz₀f : z₀' ∈ frontier S.Ω)
    {g : ℕ} {Λ_d : _root_.List ℝ}
    (T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d)
    {z' : Cn n} (hz'V : z' ∈ ord.V) (hz'f : z' ∈ frontier S.Ω)
    (ren : ∀ μ : Fin (n - S.q + 1),
      W7b.RenStepCoreOut (ord.standingAt hδ₀ z' hz'V hz'f)
        (W7b.towerRg S.NGammaVal (g + 1)) (ord.ops.Fren (ord.KStar g))
        (T₀.sys μ) ((T₀.sys μ).ψInv z') (ord.C_ren_g g)
        (ord.C_lift_g g * Real.rpow
          ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 4)))
    (v : ℕ) (hv_pos : 1 ≤ v) (hv_le : v ≤ n - S.q) (k : ℕ) where
  hk_ge : v ≤ k
  hk_le : k ≤ n - S.q + 1
  Λ_k : _root_.List ℝ
  hΛ_mem : Λ_k ∈ GammaPrime n S.q S.T
  hΛ_len : Λ_k.length = k
  rank : ℕ → ℕ
  sys_raw : ∀ m : Fin k,
    W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) (ord.standingAt hδ₀ z' hz'V hz'f)
      (ord.ops.iterF73 ((m.val + 1) - v) (ord.ops.Fren (ord.KStar g))) (rank m.val) (m.val + 1)
  tw1 : ∀ m : Fin k, (sys_raw m).Λ = Λ_k.take (m.val + 1)
  H : Fin (k - 1) → Cn n → Cn n
  E : Fin (k - 1) → Cn n → Cn n
  E_inv : Fin (k - 1) → Cn n → Cn n
  Θ_L : Fin (k - 1) → Cn n → Cn n
  Θ_L_inv : Fin (k - 1) → Cn n → Cn n
  Θ_R : Fin (k - 1) → Cn n → Cn n
  Θ_R_inv : Fin (k - 1) → Cn n → Cn n
  γ : Fin (k - 1) → ℝ
  κ : Fin (k - 1) → ℝ
  lam_prime : Fin (k - 1) → ℝ
  retained_sys : ∀ (m : Fin k) (_hm : m.val < v),
    let idx_m : Fin (n - S.q + 1) := ⟨m.val, by omega⟩
    rank m.val = T₀.rank idx_m ∧
    (sys_raw m).ψ = (ren idx_m).pre.ψ ∧
    (sys_raw m).rSys = (ren idx_m).pre.rSys ∧
    (sys_raw m).Pi = (ren idx_m).pre.Pi ∧
    (sys_raw m).Λ = (ren idx_m).pre.Λ
  retained_link : ∀ (idx : Fin (k - 1)) (hlt : idx.val + 1 < v),
    let link : Fin (n - S.q) := ⟨idx.val, by omega⟩
    H idx = (ren link.castSucc).ΘInv ∘ T₀.H link ∘ (ren link.succ).Θ ∧
    E idx = T₀.E link ∧
    E_inv idx = T₀.E_inv link ∧
    Θ_L idx = T₀.Θ_L link ∘ (ren link.castSucc).Θ ∧
    Θ_L_inv idx = (ren link.castSucc).ΘInv ∘ T₀.Θ_L_inv link ∧
    Θ_R idx = T₀.Θ_R link ∘ (ren link.succ).Θ ∧
    Θ_R_inv idx = (ren link.succ).ΘInv ∘ T₀.Θ_R_inv link ∧
    γ idx = T₀.γ link ∧
    κ idx = T₀.κ link ∧
    lam_prime idx = T₀.lam_prime link
  fresh_link : ∀ (idx : Fin (k - 1)) (hge : v ≤ idx.val + 1),
    let K_curr := ord.ops.iterF73 ((idx.val + 1) - v) (ord.ops.Fren (ord.KStar g))
    ∃ (p₀ : ℕ)
      (sys₀ : W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) (ord.standingAt hδ₀ z' hz'V hz'f)
        K_curr p₀ (idx.val + 1))
      (out : W7b.ExtStepCoreOut (W7b.towerRg S.NGammaVal (g + 1)) (ord.ops.F73 K_curr)
        (by have := idx.isLt; change idx.val + 1 ≤ n - S.q; omega) sys₀
        (ord.ops.κ_fn K_curr) (ord.ops.C_E_fn K_curr)),
      rank idx.val = p₀ ∧
      (sys_raw ⟨idx.val, by omega⟩).ψ = sys₀.ψ ∧
      (sys_raw ⟨idx.val, by omega⟩).rSys = sys₀.rSys ∧
      (sys_raw ⟨idx.val, by omega⟩).Pi = sys₀.Pi ∧
      (sys_raw ⟨idx.val, by omega⟩).Λ = sys₀.Λ ∧
      rank (idx.val + 1) = out.pPlus ∧
      (sys_raw ⟨idx.val + 1, by omega⟩).ψ = out.pre.ψ ∧
      (sys_raw ⟨idx.val + 1, by omega⟩).rSys = out.pre.rSys ∧
      (sys_raw ⟨idx.val + 1, by omega⟩).Pi = out.pre.Pi ∧
      (sys_raw ⟨idx.val + 1, by omega⟩).Λ = out.pre.Λ ∧
      H idx = out.E ∧
      E idx = out.E ∧
      E_inv idx = out.EInv ∧
      Θ_L idx = _root_.id ∧
      Θ_L_inv idx = _root_.id ∧
      Θ_R idx = _root_.id ∧
      Θ_R_inv idx = _root_.id ∧
      γ idx = out.γ ∧
      κ idx = out.κ ∧
      lam_prime idx = out.lamSucc


private theorem extStep_cast_lam {n : ℕ}
    {R₀ R : ℝ} {S_pt : StandingData n} {K₁ K₂ Kout₁ Kout₂ : W7b.ConstPackage}
    {p₁ p₂ v₁ v₂ : ℕ} (hK : K₁ = K₂) (hKo : Kout₁ = Kout₂) (hp : p₁ = p₂) (hv : v₁ = v₂)
    (hv₁ : v₁ ≤ n - S_pt.q) (hv₂ : v₂ ≤ n - S_pt.q)
    (sys₁ : W7b.Tracked R₀ S_pt K₁ p₁ v₁)
    (sys₂ : W7b.Tracked R₀ S_pt K₂ p₂ v₂)
    (hsys : sys₂ = trackedCast hK hp hv sys₁)
    {κ₁ κ₂ C₁ C₂ : ℝ} (hκ : κ₁ = κ₂) (hC : C₁ = C₂)
    (out₂ : W7b.ExtStepCoreOut R Kout₂ hv₂ sys₂ κ₂ C₂) :
    ∃ out₁ : W7b.ExtStepCoreOut R Kout₁ hv₁ sys₁ κ₁ C₁, out₁.lamNext = out₂.lamNext := by
  subst hK; subst hKo; subst hp; subst hv; subst hκ; subst hC; subst hsys
  exact ⟨out₂, rfl⟩

private theorem exists_fresh_cast {n : ℕ} {S : W7b.standing n} (ord : W7b.constantOrder S)
    {S'_pt : StandingData n} {g v k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (hk₂ : k₂ ≤ n - S'_pt.q)
    (K_curr : W7b.ConstPackage)
    (hK : K_curr = ord.ops.iterF73 (k₁ - v) (ord.ops.Fren (ord.KStar g)))
    (p₀ : ℕ)
    (sys₀ : W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) S'_pt K_curr p₀ k₁)
    (out : W7b.ExtStepCoreOut (W7b.towerRg S.NGammaVal (g + 1)) (ord.ops.F73 K_curr)
      (hk ▸ hk₂) sys₀ (ord.ops.κ_fn K_curr) (ord.ops.C_E_fn K_curr))
    {rank_prev rank_next : ℕ}
    {ψp ψn : Cn n → Cn n} {rp rn : Fin n → Cn n → ℝ} {Pip Pin : ℝ} {Λp Λn : _root_.List ℝ}
    {H_val E_val E_inv_val Θ_L_val Θ_L_inv_val Θ_R_val Θ_R_inv_val : Cn n → Cn n}
    {γ_val κ_val lp_val : ℝ}
    (hrp : rank_prev = p₀) (hψp : ψp = sys₀.ψ) (hrp_s : rp = sys₀.rSys)
    (hPip : Pip = sys₀.Pi) (hΛp : Λp = sys₀.Λ)
    (hrn : rank_next = out.pPlus) (hψn : ψn = out.pre.ψ) (hrn_s : rn = out.pre.rSys)
    (hPin : Pin = out.pre.Pi) (hΛn : Λn = out.pre.Λ)
    (hH : H_val = out.E) (hE : E_val = out.E) (hEinv : E_inv_val = out.EInv)
    (hΘL : Θ_L_val = _root_.id) (hΘLinv : Θ_L_inv_val = _root_.id)
    (hΘR : Θ_R_val = _root_.id) (hΘRinv : Θ_R_inv_val = _root_.id)
    (hγ : γ_val = out.γ) (hκ : κ_val = out.κ) (hlp : lp_val = out.lamSucc) :
    let K' := ord.ops.iterF73 (k₂ - v) (ord.ops.Fren (ord.KStar g))
    ∃ (p' : ℕ)
      (sys' : W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) S'_pt K' p' k₂)
      (out' : W7b.ExtStepCoreOut (W7b.towerRg S.NGammaVal (g + 1)) (ord.ops.F73 K')
        hk₂ sys' (ord.ops.κ_fn K') (ord.ops.C_E_fn K')),
      rank_prev = p' ∧ ψp = sys'.ψ ∧ rp = sys'.rSys ∧ Pip = sys'.Pi ∧ Λp = sys'.Λ ∧
      rank_next = out'.pPlus ∧ ψn = out'.pre.ψ ∧ rn = out'.pre.rSys ∧
      Pin = out'.pre.Pi ∧ Λn = out'.pre.Λ ∧
      H_val = out'.E ∧ E_val = out'.E ∧ E_inv_val = out'.EInv ∧
      Θ_L_val = _root_.id ∧ Θ_L_inv_val = _root_.id ∧
      Θ_R_val = _root_.id ∧ Θ_R_inv_val = _root_.id ∧
      γ_val = out'.γ ∧ κ_val = out'.κ ∧ lp_val = out'.lamSucc := by
  subst hk
  subst hK
  exact ⟨p₀, sys₀, out, hrp, hψp, hrp_s, hPip, hΛp, hrn, hψn, hrn_s, hPin, hΛn,
    hH, hE, hEinv, hΘL, hΘLinv, hΘR, hΘRinv, hγ, hκ, hlp⟩

namespace RebuiltChain

private noncomputable def castK {n : ℕ} {S : W7b.standing n} {ord : W7b.constantOrder S}
    {δ₀ : ℝ} {hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star}
    {z₀' : Cn n} {hz₀V : z₀' ∈ ord.V} {hz₀f : z₀' ∈ frontier S.Ω}
    {g : ℕ} {Λ_d : _root_.List ℝ}
    {T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d}
    {z' : Cn n} {hz'V : z' ∈ ord.V} {hz'f : z' ∈ frontier S.Ω}
    {ren : ∀ μ : Fin (n - S.q + 1),
      W7b.RenStepCoreOut (ord.standingAt hδ₀ z' hz'V hz'f)
        (W7b.towerRg S.NGammaVal (g + 1)) (ord.ops.Fren (ord.KStar g))
        (T₀.sys μ) ((T₀.sys μ).ψInv z') (ord.C_ren_g g)
        (ord.C_lift_g g * Real.rpow
          ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 4))}
    {v : ℕ} {hv_pos : 1 ≤ v} {hv_le : v ≤ n - S.q} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (RC : RebuiltChain ord hδ₀ hz₀V hz₀f T₀ hz'V hz'f ren v hv_pos hv_le k₁) :
    RebuiltChain ord hδ₀ hz₀V hz₀f T₀ hz'V hz'f ren v hv_pos hv_le k₂ := by
  subst hk; exact RC

private theorem castK_Λ_k {n : ℕ} {S : W7b.standing n} {ord : W7b.constantOrder S}
    {δ₀ : ℝ} {hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star}
    {z₀' : Cn n} {hz₀V : z₀' ∈ ord.V} {hz₀f : z₀' ∈ frontier S.Ω}
    {g : ℕ} {Λ_d : _root_.List ℝ}
    {T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d}
    {z' : Cn n} {hz'V : z' ∈ ord.V} {hz'f : z' ∈ frontier S.Ω}
    {ren : ∀ μ : Fin (n - S.q + 1),
      W7b.RenStepCoreOut (ord.standingAt hδ₀ z' hz'V hz'f)
        (W7b.towerRg S.NGammaVal (g + 1)) (ord.ops.Fren (ord.KStar g))
        (T₀.sys μ) ((T₀.sys μ).ψInv z') (ord.C_ren_g g)
        (ord.C_lift_g g * Real.rpow
          ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 4))}
    {v : ℕ} {hv_pos : 1 ≤ v} {hv_le : v ≤ n - S.q} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (RC : RebuiltChain ord hδ₀ hz₀V hz₀f T₀ hz'V hz'f ren v hv_pos hv_le k₁) :
    (RC.castK hk).Λ_k = RC.Λ_k := by
  subst hk; rfl

private noncomputable def init {n : ℕ} {S : W7b.standing n} (ord : W7b.constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    {z₀' : Cn n} (hz₀V : z₀' ∈ ord.V) (hz₀f : z₀' ∈ frontier S.Ω)
    {g : ℕ} {Λ_d : _root_.List ℝ}
    (T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d)
    {z' : Cn n} (hz'V : z' ∈ ord.V) (hz'f : z' ∈ frontier S.Ω)
    (ren : ∀ μ : Fin (n - S.q + 1),
      W7b.RenStepCoreOut (ord.standingAt hδ₀ z' hz'V hz'f)
        (W7b.towerRg S.NGammaVal (g + 1)) (ord.ops.Fren (ord.KStar g))
        (T₀.sys μ) ((T₀.sys μ).ψInv z') (ord.C_ren_g g)
        (ord.C_lift_g g * Real.rpow
          ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 4)))
    (v : ℕ) (hv_pos : 1 ≤ v) (hv_le : v ≤ n - S.q)
    (hren_iv : ∀ μ : Fin (n - S.q + 1), (ren μ).pre.SatisfiesIv)
    (hsat_lt : ∀ (m : ℕ) (hm : m < v),
      (ren ⟨m, Nat.lt_trans hm (Nat.lt_succ_of_le hv_le)⟩).pre.SatisfiesX) :
    RebuiltChain ord hδ₀ hz₀V hz₀f T₀ hz'V hz'f ren v hv_pos hv_le v :=
  let rankFn : ℕ → ℕ := fun m => if hm : m < n - S.q + 1 then T₀.rank ⟨m, hm⟩ else 0
  let sysFn : ∀ m : Fin v,
      W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) (ord.standingAt hδ₀ z' hz'V hz'f)
        (ord.ops.iterF73 ((m.val + 1) - v) (ord.ops.Fren (ord.KStar g))) (rankFn m.val) (m.val + 1) :=
    fun m =>
      let idx_m : Fin (n - S.q + 1) := ⟨m.val, Nat.lt_trans m.isLt (Nat.lt_succ_of_le hv_le)⟩
      trackedCast
        (congrArg (fun j => ord.ops.iterF73 j (ord.ops.Fren (ord.KStar g)))
          (by have := m.isLt; omega : 0 = (m.val + 1) - v))
        (by dsimp [rankFn]; split_ifs; rfl; exfalso; have := idx_m.isLt; omega : T₀.rank idx_m = rankFn m.val) rfl
        ((ren idx_m).pre.toTracked (hren_iv idx_m) (hsat_lt m.val m.isLt))
  { hk_ge := le_rfl
    hk_le := Nat.le_trans hv_le (Nat.le_succ _)
    Λ_k := Λ_d.take v
    hΛ_mem := by
      let idx_vm1 : Fin (n - S.q + 1) := ⟨v - 1, by omega⟩
      have hmem := (T₀.sys idx_vm1).cl_i_mem
      have heq1 : (T₀.sys idx_vm1).Λ = Λ_d.take v :=
        (T₀.tw1_multitype idx_vm1).trans
          (congrArg (fun k => Λ_d.take k) (show idx_vm1.val + 1 = v by dsimp [idx_vm1]; omega))
      exact heq1 ▸ hmem
    hΛ_len := by
      have hlen : Λ_d.length = n - S.q + 1 := T₀.hΛ_d_len
      exact _root_.List.length_take_of_le (by rw [hlen]; omega)
    rank := rankFn
    sys_raw := sysFn
    tw1 := fun m => by
      let idx_m : Fin (n - S.q + 1) := ⟨m.val, Nat.lt_trans m.isLt (Nat.lt_succ_of_le hv_le)⟩
      have htake : (Λ_d.take v).take (m.val + 1) = Λ_d.take (idx_m.val + 1) := by
        rw [_root_.List.take_take, Nat.min_eq_left (by omega)]
      refine (trackedCast_Λ _ _ _ _).trans ?_
      change (ren idx_m).pre.Λ = (Λ_d.take v).take (m.val + 1)
      rw [(ren idx_m).pre_Λ, T₀.tw1_multitype idx_m, htake]
    H := fun idx =>
      let link : Fin (n - S.q) := ⟨idx.val, by have := idx.isLt; omega⟩
      (ren link.castSucc).ΘInv ∘ T₀.H link ∘ (ren link.succ).Θ
    E := fun idx =>
      let link : Fin (n - S.q) := ⟨idx.val, by have := idx.isLt; omega⟩
      T₀.E link
    E_inv := fun idx =>
      let link : Fin (n - S.q) := ⟨idx.val, by have := idx.isLt; omega⟩
      T₀.E_inv link
    Θ_L := fun idx =>
      let link : Fin (n - S.q) := ⟨idx.val, by have := idx.isLt; omega⟩
      T₀.Θ_L link ∘ (ren link.castSucc).Θ
    Θ_L_inv := fun idx =>
      let link : Fin (n - S.q) := ⟨idx.val, by have := idx.isLt; omega⟩
      (ren link.castSucc).ΘInv ∘ T₀.Θ_L_inv link
    Θ_R := fun idx =>
      let link : Fin (n - S.q) := ⟨idx.val, by have := idx.isLt; omega⟩
      T₀.Θ_R link ∘ (ren link.succ).Θ
    Θ_R_inv := fun idx =>
      let link : Fin (n - S.q) := ⟨idx.val, by have := idx.isLt; omega⟩
      (ren link.succ).ΘInv ∘ T₀.Θ_R_inv link
    γ := fun idx =>
      let link : Fin (n - S.q) := ⟨idx.val, by have := idx.isLt; omega⟩
      T₀.γ link
    κ := fun idx =>
      let link : Fin (n - S.q) := ⟨idx.val, by have := idx.isLt; omega⟩
      T₀.κ link
    lam_prime := fun idx =>
      let link : Fin (n - S.q) := ⟨idx.val, by have := idx.isLt; omega⟩
      T₀.lam_prime link
    retained_sys := fun m _hm => by
      let idx_m : Fin (n - S.q + 1) := ⟨m.val, by have := m.isLt; omega⟩
      refine ⟨by dsimp [rankFn]; split_ifs; rfl; exfalso; have := idx_m.isLt; omega, ?_, ?_, ?_, ?_⟩
      · exact (trackedCast_ψ _ _ _ _).trans rfl
      · exact (trackedCast_rSys _ _ _ _).trans rfl
      · exact (trackedCast_Pi _ _ _ _).trans rfl
      · exact (trackedCast_Λ _ _ _ _).trans rfl
    retained_link := fun idx hlt =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    fresh_link := fun idx hge => absurd hge (by omega) }

private noncomputable def snoc {n : ℕ} {S : W7b.standing n} {ord : W7b.constantOrder S}
    {δ₀ : ℝ} {hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star}
    {z₀' : Cn n} {hz₀V : z₀' ∈ ord.V} {hz₀f : z₀' ∈ frontier S.Ω}
    {g : ℕ} {Λ_d : _root_.List ℝ}
    {T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d}
    {z' : Cn n} {hz'V : z' ∈ ord.V} {hz'f : z' ∈ frontier S.Ω}
    {ren : ∀ μ : Fin (n - S.q + 1),
      W7b.RenStepCoreOut (ord.standingAt hδ₀ z' hz'V hz'f)
        (W7b.towerRg S.NGammaVal (g + 1)) (ord.ops.Fren (ord.KStar g))
        (T₀.sys μ) ((T₀.sys μ).ψInv z') (ord.C_ren_g g)
        (ord.C_lift_g g * Real.rpow
          ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 4))}
    {v : ℕ} {hv_pos : 1 ≤ v} {hv_le : v ≤ n - S.q} {k : ℕ}
    (RC : RebuiltChain ord hδ₀ hz₀V hz₀f T₀ hz'V hz'f ren v hv_pos hv_le k)
    (hk : k ≤ n - S.q)
    {p_curr : ℕ}
    (sys_curr : W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) (ord.standingAt hδ₀ z' hz'V hz'f)
      (ord.ops.iterF73 (k - v) (ord.ops.Fren (ord.KStar g))) p_curr k)
    (hp_curr : RC.rank (k - 1) = p_curr)
    (hψ_curr : (RC.sys_raw ⟨k - 1, by have := RC.hk_ge; omega⟩).ψ = sys_curr.ψ)
    (hrSys_curr : (RC.sys_raw ⟨k - 1, by have := RC.hk_ge; omega⟩).rSys = sys_curr.rSys)
    (hPi_curr : (RC.sys_raw ⟨k - 1, by have := RC.hk_ge; omega⟩).Pi = sys_curr.Pi)
    (hΛ_curr : (RC.sys_raw ⟨k - 1, by have := RC.hk_ge; omega⟩).Λ = sys_curr.Λ)
    (out : W7b.ExtStepCoreOut (W7b.towerRg S.NGammaVal (g + 1))
      (ord.ops.F73 (ord.ops.iterF73 (k - v) (ord.ops.Fren (ord.KStar g))))
      hk sys_curr
      (ord.ops.κ_fn (ord.ops.iterF73 (k - v) (ord.ops.Fren (ord.KStar g))))
      (ord.ops.C_E_fn (ord.ops.iterF73 (k - v) (ord.ops.Fren (ord.KStar g)))))
    (hiv : out.pre.SatisfiesIv) :
    RebuiltChain ord hδ₀ hz₀V hz₀f T₀ hz'V hz'f ren v hv_pos hv_le (k + 1) :=
  let sys_next := out.pre.toTracked hiv out.satX
  let rank' : ℕ → ℕ := fun m => if m < k then RC.rank m else out.pPlus
  let sys' : ∀ m : Fin (k + 1),
      W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) (ord.standingAt hδ₀ z' hz'V hz'f)
        (ord.ops.iterF73 ((m.val + 1) - v) (ord.ops.Fren (ord.KStar g))) (rank' m.val) (m.val + 1) :=
    fun m =>
      if hm : m.val < k then
        trackedCast rfl (by simp [rank', hm]) rfl (RC.sys_raw ⟨m.val, hm⟩)
      else
        trackedCast
          (congrArg (fun j => ord.ops.iterF73 j (ord.ops.Fren (ord.KStar g)))
            (by have := RC.hk_ge; have := m.isLt; omega : (k - v) + 1 = (m.val + 1) - v))
          (by simp [rank', hm]) (by have := m.isLt; omega : k + 1 = m.val + 1) sys_next
  have hΛ_curr_full : sys_curr.Λ = RC.Λ_k := by
    rw [← hΛ_curr, RC.tw1 ⟨k - 1, by have := RC.hk_ge; omega⟩]
    have hk1 : (k - 1) + 1 = k := by have := RC.hk_ge; omega
    rw [hk1, _root_.List.take_of_length_le (by rw [RC.hΛ_len])]
  { hk_ge := Nat.le_trans RC.hk_ge (Nat.le_succ k)
    hk_le := Nat.succ_le_succ hk
    Λ_k := RC.Λ_k ++ [out.lamNext]
    hΛ_mem := by
      have hmem := sys_next.cl_i_mem
      have heq : sys_next.Λ = RC.Λ_k ++ [out.lamNext] := by
        change out.pre.Λ = RC.Λ_k ++ [out.lamNext]
        rw [out.pre_Λ, hΛ_curr_full]
        rfl
      exact heq ▸ hmem
    hΛ_len := by simp [RC.hΛ_len]
    rank := rank'
    sys_raw := sys'
    tw1 := fun m => by
      dsimp [sys']
      split_ifs with hm
      · refine (trackedCast_Λ _ _ _ _).trans ?_
        rw [RC.tw1 ⟨m.val, hm⟩,
          _root_.List.take_append_of_le_length (by rw [RC.hΛ_len]; omega)]
      · have hmk : m.val = k := by have := m.isLt; omega
        refine (trackedCast_Λ _ _ _ _).trans ?_
        change out.pre.Λ = (RC.Λ_k ++ [out.lamNext]).take (m.val + 1)
        rw [out.pre_Λ, hΛ_curr_full]
        have hlen : (RC.Λ_k ++ [out.lamNext]).length = m.val + 1 := by
          simp [RC.hΛ_len, hmk]
        rw [_root_.List.take_of_length_le hlen.le]
        rfl
    H := fun idx => if h : idx.val < k - 1 then RC.H ⟨idx.val, h⟩ else out.E
    E := fun idx => if h : idx.val < k - 1 then RC.E ⟨idx.val, h⟩ else out.E
    E_inv := fun idx => if h : idx.val < k - 1 then RC.E_inv ⟨idx.val, h⟩ else out.EInv
    Θ_L := fun idx => if h : idx.val < k - 1 then RC.Θ_L ⟨idx.val, h⟩ else _root_.id
    Θ_L_inv := fun idx => if h : idx.val < k - 1 then RC.Θ_L_inv ⟨idx.val, h⟩ else _root_.id
    Θ_R := fun idx => if h : idx.val < k - 1 then RC.Θ_R ⟨idx.val, h⟩ else _root_.id
    Θ_R_inv := fun idx => if h : idx.val < k - 1 then RC.Θ_R_inv ⟨idx.val, h⟩ else _root_.id
    γ := fun idx => if h : idx.val < k - 1 then RC.γ ⟨idx.val, h⟩ else out.γ
    κ := fun idx => if h : idx.val < k - 1 then RC.κ ⟨idx.val, h⟩ else out.κ
    lam_prime := fun idx => if h : idx.val < k - 1 then RC.lam_prime ⟨idx.val, h⟩ else out.lamSucc
    retained_sys := fun m hm => by
      have hm_lt_k : m.val < k := lt_of_lt_of_le hm RC.hk_ge
      have hr := RC.retained_sys ⟨m.val, hm_lt_k⟩ hm
      have hrank_eq : rank' m.val = RC.rank m.val := by simp [rank', hm_lt_k]
      have hsys_ψ : (sys' m).ψ = (RC.sys_raw ⟨m.val, hm_lt_k⟩).ψ := by
        dsimp [sys']; split_ifs; exact trackedCast_ψ _ _ _ _
      have hsys_rSys : (sys' m).rSys = (RC.sys_raw ⟨m.val, hm_lt_k⟩).rSys := by
        dsimp [sys']; split_ifs; exact trackedCast_rSys _ _ _ _
      have hsys_Pi : (sys' m).Pi = (RC.sys_raw ⟨m.val, hm_lt_k⟩).Pi := by
        dsimp [sys']; split_ifs; exact trackedCast_Pi _ _ _ _
      have hsys_Λ : (sys' m).Λ = (RC.sys_raw ⟨m.val, hm_lt_k⟩).Λ := by
        dsimp [sys']; split_ifs; exact trackedCast_Λ _ _ _ _
      exact ⟨hrank_eq.trans hr.1, hsys_ψ.trans hr.2.1, hsys_rSys.trans hr.2.2.1,
        hsys_Pi.trans hr.2.2.2.1, hsys_Λ.trans hr.2.2.2.2⟩
    retained_link := fun idx hlt => by
      have hlt_k1 : idx.val < k - 1 := by have := RC.hk_ge; omega
      have hrl := RC.retained_link ⟨idx.val, hlt_k1⟩ hlt
      simp only [hlt_k1, ↓reduceDIte]
      exact hrl
    fresh_link := fun idx hge => by
      by_cases hlt_k1 : idx.val < k - 1
      · have hfl := RC.fresh_link ⟨idx.val, hlt_k1⟩ hge
        rcases hfl with ⟨p₀, sys₀, out₀, hr₀, hψ₀, hrSys₀, hPi₀, hΛ₀, hr₁, hψ₁, hrSys₁, hPi₁, hΛ₁,
          hH, hE, hEinv, hΘL, hΘLinv, hΘR, hΘRinv, hγ, hκ, hlp⟩
        have hm0 : idx.val < k := by omega
        have hm1 : idx.val + 1 < k := by omega
        refine ⟨p₀, sys₀, out₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [rank', hm0, hr₀]
        · dsimp [sys']; split_ifs <;> [exact (trackedCast_ψ _ _ _ _).trans hψ₀; contradiction]
        · dsimp [sys']; split_ifs <;> [exact (trackedCast_rSys _ _ _ _).trans hrSys₀; contradiction]
        · dsimp [sys']; split_ifs <;> [exact (trackedCast_Pi _ _ _ _).trans hPi₀; contradiction]
        · dsimp [sys']; split_ifs <;> [exact (trackedCast_Λ _ _ _ _).trans hΛ₀; contradiction]
        · simp [rank', hm1, hr₁]
        · dsimp [sys']; split_ifs <;> [exact (trackedCast_ψ _ _ _ _).trans hψ₁; contradiction]
        · dsimp [sys']; split_ifs <;> [exact (trackedCast_rSys _ _ _ _).trans hrSys₁; contradiction]
        · dsimp [sys']; split_ifs <;> [exact (trackedCast_Pi _ _ _ _).trans hPi₁; contradiction]
        · dsimp [sys']; split_ifs <;> [exact (trackedCast_Λ _ _ _ _).trans hΛ₁; contradiction]
        · simp [hlt_k1, hH]
        · simp [hlt_k1, hE]
        · simp [hlt_k1, hEinv]
        · simp [hlt_k1, hΘL]
        · simp [hlt_k1, hΘLinv]
        · simp [hlt_k1, hΘR]
        · simp [hlt_k1, hΘRinv]
        · simp [hlt_k1, hγ]
        · simp [hlt_k1, hκ]
        · simp [hlt_k1, hlp]
      · have hk_eq : k = idx.val + 1 := by have := RC.hk_ge; have := idx.isLt; omega
        have hm0 : idx.val < k := by omega
        have hm0_eq : idx.val = k - 1 := by omega
        have hnot1 : ¬ idx.val + 1 < k := by omega
        have hr_prev : rank' idx.val = p_curr := by
          dsimp [rank']; split_ifs
          · rw [hm0_eq, hp_curr]
          · exfalso; omega
        have hfin : idx = ⟨k - 1, by have := RC.hk_ge; omega⟩ := Fin.ext hm0_eq
        have hψ_prev : (sys' ⟨idx.val, by omega⟩).ψ = sys_curr.ψ := by
          dsimp [sys']; split_ifs
          · exact (trackedCast_ψ _ _ _ _).trans (by rw [hfin]; exact hψ_curr)
          · contradiction
        have hrSys_prev : (sys' ⟨idx.val, by omega⟩).rSys = sys_curr.rSys := by
          dsimp [sys']; split_ifs
          · exact (trackedCast_rSys _ _ _ _).trans (by rw [hfin]; exact hrSys_curr)
          · contradiction
        have hPi_prev : (sys' ⟨idx.val, by omega⟩).Pi = sys_curr.Pi := by
          dsimp [sys']; split_ifs
          · exact (trackedCast_Pi _ _ _ _).trans (by rw [hfin]; exact hPi_curr)
          · contradiction
        have hΛ_prev : (sys' ⟨idx.val, by omega⟩).Λ = sys_curr.Λ := by
          dsimp [sys']; split_ifs
          · exact (trackedCast_Λ _ _ _ _).trans (by rw [hfin]; exact hΛ_curr)
          · contradiction
        have hr_next : rank' (idx.val + 1) = out.pPlus := by simp [rank', hnot1]
        have hψ_next : (sys' ⟨idx.val + 1, by omega⟩).ψ = out.pre.ψ := by
          dsimp [sys']; split_ifs
          · contradiction
          · exact (trackedCast_ψ _ _ _ _).trans rfl
        have hrSys_next : (sys' ⟨idx.val + 1, by omega⟩).rSys = out.pre.rSys := by
          dsimp [sys']; split_ifs
          · contradiction
          · exact (trackedCast_rSys _ _ _ _).trans rfl
        have hPi_next : (sys' ⟨idx.val + 1, by omega⟩).Pi = out.pre.Pi := by
          dsimp [sys']; split_ifs
          · contradiction
          · exact (trackedCast_Pi _ _ _ _).trans rfl
        have hΛ_next : (sys' ⟨idx.val + 1, by omega⟩).Λ = out.pre.Λ := by
          dsimp [sys']; split_ifs
          · contradiction
          · exact (trackedCast_Λ _ _ _ _).trans rfl
        exact exists_fresh_cast ord hk_eq (by change idx.val + 1 ≤ n - S.q; omega)
          (ord.ops.iterF73 (k - v) (ord.ops.Fren (ord.KStar g))) rfl p_curr sys_curr out
          hr_prev hψ_prev hrSys_prev hPi_prev hΛ_prev
          hr_next hψ_next hrSys_next hPi_next hΛ_next
          (by simp [hlt_k1]) (by simp [hlt_k1]) (by simp [hlt_k1])
          (by simp [hlt_k1]) (by simp [hlt_k1]) (by simp [hlt_k1]) (by simp [hlt_k1])
          (by simp [hlt_k1]) (by simp [hlt_k1]) (by simp [hlt_k1]) }

end RebuiltChain

/-- [c87:thm:8.1] Repaired Theorem 8.1: for every generation-`g` tower `𝓣(z₀')` (`g ≤ N_Γ - 1`) at `z₀' ∈ V ∩ bΩ` and every `z' ∈ V ∩ bΩ` with `‖z' - z₀'‖ < δ(Λ_d⁺(z₀'))^{1/2}`, there is a generation-`(g + 1)` tower `𝓣(z')` at `z'` with `Λ_d(z') ≤ Λ_d(z₀')`, given in the equality case `Λ_d(z') = Λ_d(z₀')` by the levelwise renormalized tower `(Θ^{(1)*} ℬ_1, …, Θ^{(d)*} ℬ_d)`. -/
theorem thm81 {n : ℕ} {S : W7b.standing n} (ord : W7b.constantOrder S)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) ord.δ₀_star)
    {z₀' : Cn n} (hz₀V : z₀' ∈ ord.V) (hz₀f : z₀' ∈ frontier S.Ω)
    {g : ℕ} (_ : g < S.NGammaVal) {Λ_d : _root_.List ℝ}
    (T₀ : ord.TowerAt hδ₀ z₀' hz₀V hz₀f g Λ_d)
    {z' : Cn n} (hz'V : z' ∈ ord.V) (hz'f : z' ∈ frontier S.Ω) :
    ‖z' - z₀'‖ <
      Real.rpow ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 2) →
    ∃ (Λ_d' : _root_.List ℝ) (T' : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d'),
      Λ_d' ≤ Λ_d ∧
      (Λ_d' = Λ_d →
        (∃ (ren : ∀ μ : Fin (n - S.q + 1),
            W7b.RenStepCoreOut (ord.standingAt hδ₀ z' hz'V hz'f)
              (W7b.towerRg S.NGammaVal (g + 1)) (ord.ops.Fren (ord.KStar g))
              (T₀.sys μ) ((T₀.sys μ).ψInv z') (ord.C_ren_g g)
              (ord.C_lift_g g * Real.rpow
                ((ord.standingAt hδ₀ z₀' hz₀V hz₀f).delta (seqPlus S.T Λ_d)) (1 / 4))),
          T'.rank = T₀.rank ∧
          (∀ μ : Fin (n - S.q + 1),
            (T'.sys μ).toApproxSystemData = (ren μ).pre.toApproxSystemData ∧
            (T'.sys μ).ψ = (ren μ).pre.ψ ∧
            (T'.sys μ).Pi = (ren μ).pre.Pi) ∧
          (∀ idx : Fin (n - S.q),
            T'.H idx = (ren idx.castSucc).ΘInv ∘ T₀.H idx ∘ (ren idx.succ).Θ)) ∧
        (T'.topRank = T₀.topRank ∧
          ∀ i : Fin n, T₀.topRank + 1 ≤ i.val → i.val < S.d →
            T'.topSys.rSys i 0 = T₀.topSys.rSys i (T₀.topSys.ψInv z'))) := by
  classical
  intro hdist
  have hg : g < S.NGammaVal := ‹_›
  let S_pt := ord.standingAt hδ₀ z₀' hz₀V hz₀f
  let S'_pt := ord.standingAt hδ₀ z' hz'V hz'f
  let N := S.NGammaVal
  let η_star := ord.C_lift_g g * Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4)
  have hΛ_len : Λ_d.length = n - S.q + 1 := T₀.hΛ_d_len
  -- Step 1 (T1: lift and renormalize): lift `z'` to `z''_μ`, renormalize each `ℬ_μ` onto
  -- `P_{R_{g+1}}`, verify `(iv)` under `F_ren(K^*(g)) ≤ K^*(g + 1)`, and check `(x)` at `μ = 1`.
  have step1 :
      ∃ (ren : ∀ μ : Fin (n - S.q + 1),
          W7b.RenStepCoreOut S'_pt (W7b.towerRg N (g + 1)) (ord.ops.Fren (ord.KStar g))
            (T₀.sys μ) ((T₀.sys μ).ψInv z') (ord.C_ren_g g) η_star),
        (∀ μ : Fin (n - S.q + 1),
          W7b.supNorm ((T₀.sys μ).ψInv z') ≤ η_star ∧ (ren μ).pre.SatisfiesIv) ∧
        (ren ⟨0, Nat.succ_pos _⟩).pre.SatisfiesX := by
    have hg_le : g ≤ N := hg.le
    have hg1_le : g + 1 ≤ N := Nat.succ_le_of_lt hg
    have hη_nonneg : 0 ≤ η_star :=
      mul_nonneg (ord.ops.hC_lift_fn _).le (Real.rpow_nonneg (S_pt.delta_pos _).le _)
    have hη_le_ren : η_star ≤ ord.η_ren_g g := by
      have hdel_le : S_pt.delta (seqPlus S.T Λ_d) ≤ δ₀ :=
        deltaScale_le_self S.one_le_T hδ₀.1.le (ord.lt_one_of_mem hδ₀).le _
      have hrp_le : Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4) ≤ Real.rpow δ₀ (1 / 4) :=
        Real.rpow_le_rpow (S_pt.delta_pos _).le hdel_le (by norm_num)
      exact (mul_le_mul_of_nonneg_left hrp_le (ord.ops.hC_lift_fn _).le).trans
        ((ord.lift_rpow_le_eta hδ₀ hg_le).trans (min_le_left _ _))
    have hRg1_le_sub : W7b.towerRg N (g + 1) ≤ W7b.towerRg N g - ord.C_ren_g g * η_star := by
      have hdel_le : S_pt.delta (seqPlus S.T Λ_d) ≤ δ₀ :=
        deltaScale_le_self S.one_le_T hδ₀.1.le (ord.lt_one_of_mem hδ₀).le _
      have hrp_le : Real.rpow (S_pt.delta (seqPlus S.T Λ_d)) (1 / 4) ≤ Real.rpow δ₀ (1 / 4) :=
        Real.rpow_le_rpow (S_pt.delta_pos _).le hdel_le (by norm_num)
      have h1 : ord.C_ren_g g * η_star ≤
          ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4) := by
        calc ord.C_ren_g g * η_star
            ≤ ord.C_ren_g g * (ord.C_lift_g g * Real.rpow δ₀ (1 / 4)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrp_le (ord.ops.hC_lift_fn _).le)
                (lt_of_lt_of_le zero_lt_one (ord.ops.hC_ren_fn _)).le
          _ = ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4) := by ring
      have h4 : 4 * (ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4)) ≤
          W7b.towerRg N g - W7b.towerRg N (g + 1) := by
        simpa [N, mul_assoc] using ord.ren_lift_le_quarter_step hδ₀ hg_le
      have hnn : 0 ≤ ord.C_ren_g g * ord.C_lift_g g * Real.rpow δ₀ (1 / 4) :=
        mul_nonneg (mul_nonneg (lt_of_lt_of_le zero_lt_one (ord.ops.hC_ren_fn _)).le
          (ord.ops.hC_lift_fn _).le) (Real.rpow_nonneg hδ₀.1.le _)
      linarith
    have hlift_bound : ∀ μ : Fin (n - S.q + 1), W7b.supNorm ((T₀.sys μ).ψInv z') ≤ η_star :=
      fun μ => ord.h4.lift_sound hδ₀.1 (ord.lt_one_of_mem hδ₀) (ord.V_subset_U₀ hz₀V) hz₀f T₀
        (ord.lift_rpow_lt_one hδ₀ hg_le) hdist μ
    have hren_ex : ∀ μ : Fin (n - S.q + 1),
        Nonempty (W7b.RenStepCoreOut S'_pt (W7b.towerRg N (g + 1)) (ord.ops.Fren (ord.KStar g))
          (T₀.sys μ) ((T₀.sys μ).ψInv z') (ord.C_ren_g g) η_star) := by
      intro μ
      have hψ_z' : (T₀.sys μ).ψ ((T₀.sys μ).ψInv z') = z' :=
        (T₀.sys μ).cl_ii_rightInv z'
      have hz'U_eq : (T₀.sys μ).ψ ((T₀.sys μ).ψInv z') ∈ S.U₀ := by
        rw [hψ_z']; exact ord.V_subset_U₀ hz'V
      have hz'f_eq : (T₀.sys μ).ψ ((T₀.sys μ).ψInv z') ∈ frontier S.Ω := by
        rw [hψ_z']; exact hz'f
      have hout := ord.h4.ren_sound hδ₀.1 (ord.lt_one_of_mem hδ₀) (ord.V_subset_U₀ hz₀V) hz₀f
        (T₀.sys μ) (ord.δ₀_le_deltaSix_KStar hδ₀ hg_le) (W7b.one_lt_towerRg hg_le)
        hη_nonneg hη_le_ren (hlift_bound μ) hz'U_eq hz'f_eq
        (W7b.one_lt_towerRg hg1_le).le hRg1_le_sub
      have hS'_eq : S.toStandingData hδ₀.1 (ord.lt_one_of_mem hδ₀)
          ((T₀.sys μ).ψ ((T₀.sys μ).ψInv z')) hz'U_eq hz'f_eq = S'_pt := by
        change S.toStandingData hδ₀.1 (ord.lt_one_of_mem hδ₀)
          ((T₀.sys μ).ψ ((T₀.sys μ).ψInv z')) hz'U_eq hz'f_eq =
          S.toStandingData hδ₀.1 (ord.lt_one_of_mem hδ₀) z' (ord.V_subset_U₀ hz'V) hz'f
        congr 1
      rwa [hS'_eq] at hout
    let ren : ∀ μ : Fin (n - S.q + 1),
        W7b.RenStepCoreOut S'_pt (W7b.towerRg N (g + 1)) (ord.ops.Fren (ord.KStar g))
          (T₀.sys μ) ((T₀.sys μ).ψInv z') (ord.C_ren_g g) η_star :=
      fun μ => Classical.choice (hren_ex μ)
    have hFren_dom_all : (ord.ops.Fren (ord.KStar g)).Dominates ord.KStarAll :=
      (ord.ops.Fren_dominates_KStar_succ S g).trans (ord.ops.KStar_dominates_KStarAll S hg1_le)
    refine ⟨ren, fun μ => ⟨hlift_bound μ, ord.h7.tail_sound hδ₀.1 (ord.lt_one_of_mem hδ₀)
      (ord.δ₀_le_tail hδ₀) hz'V hz'f (ren μ).pre hFren_dom_all⟩,
      (ren ⟨0, Nat.succ_pos _⟩).satX_one rfl⟩
  obtain ⟨ren, hren_prop, hren_x0⟩ := step1
  have hren_iv : ∀ μ : Fin (n - S.q + 1), (ren μ).pre.SatisfiesIv := fun μ => (hren_prop μ).2
  -- Step 2 (T2: equality case): if every `ℬ̃_μ` satisfies `(x)`, the renormalized tower at `z'`
  -- has generation `g + 1` and multitype `Λ_d`, and matches all equality-case fields.
  have step2 :
      (∀ μ : Fin (n - S.q + 1), (ren μ).pre.SatisfiesX) →
      ∃ T_eq : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d,
        (T_eq.rank = T₀.rank ∧
          (∀ μ : Fin (n - S.q + 1),
            (T_eq.sys μ).toApproxSystemData = (ren μ).pre.toApproxSystemData ∧
            (T_eq.sys μ).ψ = (ren μ).pre.ψ ∧
            (T_eq.sys μ).Pi = (ren μ).pre.Pi) ∧
          (∀ idx : Fin (n - S.q),
            T_eq.H idx = (ren idx.castSucc).ΘInv ∘ T₀.H idx ∘ (ren idx.succ).Θ)) ∧
        (T_eq.topRank = T₀.topRank ∧
          ∀ i : Fin n, T₀.topRank + 1 ≤ i.val → i.val < S.d →
            T_eq.topSys.rSys i 0 = T₀.topSys.rSys i (T₀.topSys.ψInv z')) := by
    intro hallX
    have hg1_le : g + 1 ≤ N := Nat.succ_le_of_lt hg
    have htw4_transfer : ∀ idx : Fin (n - S.q),
        W7b.IsTowerLinkTW4 S'_pt (Λ_d.take (idx.val + 1))
          (Λ_d[idx.val + 1]'(by have := idx.isLt; rw [hΛ_len]; omega))
          (T₀.lam_prime idx) (T₀.γ idx) := fun idx =>
      { mem_GammaT := (T₀.tw4 idx).mem_GammaT
        lam_lt := (T₀.tw4 idx).lam_lt
        lam_le_T := (T₀.tw4 idx).lam_le_T
        γ_eq := (T₀.tw4 idx).γ_eq }
    let T_eq : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) Λ_d :=
      { hg := hg1_le
        hCtow_nonneg := (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S (g + 1))).le
        hCE_pos := ord.ops.C_E_star_pos S
        hκ_star := ord.ops.κ_star_mem_Ioc S
        hΛ_d_mem := T₀.hΛ_d_mem
        hΛ_d_len := T₀.hΛ_d_len
        rank := T₀.rank
        sys := fun μ =>
          ((ren μ).pre.toTracked (hren_iv μ) (hallX μ)).mono_package
            (ord.ops.Fren_dominates_KStar_succ S g)
        tw1_multitype := fun μ => by
          change (ren μ).pre.Λ = Λ_d.take (μ.val + 1)
          rw [(ren μ).pre_Λ, T₀.tw1_multitype μ]
        H := fun idx => (ren idx.castSucc).ΘInv ∘ T₀.H idx ∘ (ren idx.succ).Θ
        E := T₀.E
        E_inv := T₀.E_inv
        Θ_L := fun idx => T₀.Θ_L idx ∘ (ren idx.castSucc).Θ
        Θ_L_inv := fun idx => (ren idx.castSucc).ΘInv ∘ T₀.Θ_L_inv idx
        Θ_R := fun idx => T₀.Θ_R idx ∘ (ren idx.succ).Θ
        Θ_R_inv := fun idx => (ren idx.succ).ΘInv ∘ T₀.Θ_R_inv idx
        γ := T₀.γ
        κ := T₀.κ
        lam_prime := T₀.lam_prime
        tw2 := fun idx =>
          (ord.retainedLink_tw2_tw3 hδ₀ hz₀V hz₀f hg T₀ hz'V hz'f idx
            (ren idx.castSucc) (ren idx.succ)).1
        tw3 := fun idx =>
          (ord.retainedLink_tw2_tw3 hδ₀ hz₀V hz₀f hg T₀ hz'V hz'f idx
            (ren idx.castSucc) (ren idx.succ)).2
        tw4 := htw4_transfer }
    refine ⟨T_eq, ⟨rfl, fun μ => ⟨rfl, rfl, rfl⟩, fun idx => rfl⟩, rfl, fun i hi1 hid => ?_⟩
    have h0_mem : (0 : Cn n) ∈ polydiscR n (W7b.towerRg N (g + 1)) :=
      fun _ => by simpa using lt_trans zero_lt_one (W7b.one_lt_towerRg hg1_le)
    let topI : Fin (n - S.q + 1) := ⟨n - S.q, Nat.lt_succ_self _⟩
    change (ren topI).pre.rSys i 0 = T₀.topSys.rSys i (T₀.topSys.ψInv z')
    rw [(ren topI).pre_rSys i (Or.inr ⟨hi1, hid⟩) 0 h0_mem, (ren topI).Θ_zero]
    rfl
  by_cases hallX : ∀ μ : Fin (n - S.q + 1), (ren μ).pre.SatisfiesX
  · obtain ⟨T_eq, hT_eq1, hT_eq2⟩ := step2 hallX
    exact ⟨Λ_d, T_eq, le_rfl, fun _ => ⟨⟨ren, hT_eq1⟩, hT_eq2⟩⟩
  · -- Step 3 (T3: first failing level): let `v + 1` (0-based `v`) be minimal violating `(x)`.
    have step3 :
        ∃ (v : ℕ) (hv_pos : 1 ≤ v) (hv_le : v ≤ n - S.q),
          (∀ (m : ℕ) (hm : m < v),
            (ren ⟨m, Nat.lt_trans hm (Nat.lt_succ_of_le hv_le)⟩).pre.SatisfiesX) ∧
          ¬ (ren ⟨v, Nat.lt_succ_of_le hv_le⟩).pre.SatisfiesX := by
      rw [not_forall] at hallX
      have hex_nat : ∃ m : ℕ, ∃ hm : m < n - S.q + 1, ¬ (ren ⟨m, hm⟩).pre.SatisfiesX := by
        rcases hallX with ⟨μ, hnot⟩
        exact ⟨μ.val, μ.isLt, hnot⟩
      let v : ℕ := Nat.find hex_nat
      obtain ⟨hv_lt_d, hviol_v⟩ := Nat.find_spec hex_nat
      have hv_ne_zero : v ≠ 0 := by
        intro hv0
        have hfin0 : (⟨v, hv_lt_d⟩ : Fin (n - S.q + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext hv0
        rw [hfin0] at hviol_v
        exact hviol_v hren_x0
      have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero hv_ne_zero
      have hv_le : v ≤ n - S.q := Nat.lt_succ_iff.mp hv_lt_d
      have hsat_lt : ∀ (m : ℕ) (hm : m < v),
          (ren ⟨m, Nat.lt_trans hm (Nat.lt_succ_of_le hv_le)⟩).pre.SatisfiesX := by
        intro m hm
        by_contra hnot
        exact Nat.find_min hex_nat hm ⟨Nat.lt_trans hm (Nat.lt_succ_of_le hv_le), hnot⟩
      exact ⟨v, hv_pos, hv_le, hsat_lt, hviol_v⟩
    obtain ⟨v, hv_pos, hv_le, hsat_lt, hviol_v⟩ := step3
    let idx_v : Fin (n - S.q) := ⟨v - 1, by omega⟩
    have hv_idx : idx_v.val + 1 ≤ n - S.q := by dsimp [idx_v]; omega
    let sys_v_raw : W7b.Tracked (W7b.towerRg N (g + 1)) S'_pt (ord.ops.Fren (ord.KStar g))
        (T₀.rank idx_v.castSucc) (idx_v.val + 1) :=
      (ren idx_v.castSucc).pre.toTracked (hren_iv idx_v.castSucc) (hsat_lt (v - 1) (by omega))
    let sys_v : W7b.Tracked (W7b.towerRg N (g + 1)) S'_pt (ord.KStar (g + 1))
        (T₀.rank idx_v.castSucc) (idx_v.val + 1) :=
      sys_v_raw.mono_package (ord.ops.Fren_dominates_KStar_succ S g)
    -- Step 4 (T4: transfer): every minimizer of `D_{v+1}^{(T)}(δ(Λ_{v+1}(z₀')))` for `ℬ̃_v`
    -- has index `< l` where `λ^l = λ_{v+1}(z₀')`.
    have step4 :
        ∃ l : Fin (sys_v.toSec5Standing hv_idx).candCount,
          (sys_v.toSec5Standing hv_idx).candLam l =
            Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) ∧
          ((sys_v.toSec5Standing hv_idx).candMinSet l).Nonempty ∧
          ∀ j ∈ (sys_v.toSec5Standing hv_idx).candMinSet l, j.val < l.val := by
      have hg_le : g ≤ N := hg.le
      have hg1_le : g + 1 ≤ N := Nat.succ_le_of_lt hg
      have hidx_s : idx_v.succ = ⟨v, Nat.lt_succ_of_le hv_le⟩ := Fin.ext (by simp [idx_v]; omega)
      have hidx_val1 : idx_v.val + 1 = v := by simp [idx_v]; omega
      have hviol_succ : ¬ (ren idx_v.succ).pre.SatisfiesX := by rwa [hidx_s]
      have hret_v := ord.retainedLink_tw2_tw3 hδ₀ hz₀V hz₀f hg T₀ hz'V hz'f idx_v
        (ren idx_v.castSucc) (ren idx_v.succ)
      have hsys_v_Λ : sys_v.Λ = Λ_d.take v :=
        ((ren idx_v.castSucc).pre_Λ).trans
          ((T₀.tw1_multitype idx_v.castSucc).trans (congrArg (fun k => Λ_d.take k) hidx_val1))
      have htake_v1_mem : Λ_d.take v ++ [Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le)] ∈
          GammaPrime n S.q S.T := by
        have hmem := (T₀.sys idx_v.succ).cl_i_mem
        have h1 : (T₀.sys idx_v.succ).Λ = Λ_d.take (v + 1) :=
          (T₀.tw1_multitype idx_v.succ).trans
            (congrArg (fun k => Λ_d.take k) (by change idx_v.val + 1 + 1 = v + 1; omega))
        have h2 : Λ_d.take (v + 1) =
            Λ_d.take v ++ [Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le)] :=
          (_root_.List.take_append_getElem (by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le)).symm
        exact (h1.trans h2) ▸ hmem
      have hlam_in_cand : Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) ∈
          candidates S.T (sys_v.toSec5Standing hv_idx).Λ := by
        change Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) ∈
          candidates S.T sys_v.Λ
        have hlen_v : (Λ_d.take v).length ≤ n - S.q := by
          rw [_root_.List.length_take_of_le (by rw [hΛ_len]; omega)]; exact hv_le
        have hin_take : Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) ∈
            candidates S.T (Λ_d.take v) :=
          (mem_candidates_iff_of_mem_GammaPrime (hsys_v_Λ ▸ sys_v.cl_i_mem)).mpr
            ((append_mem_GammaPrime_iff (hsys_v_Λ ▸ sys_v.cl_i_mem) hlen_v _).mp
              htake_v1_mem)
        exact hsys_v_Λ.symm ▸ hin_take
      obtain ⟨l_nat, hl_lt, hl_eq⟩ := _root_.List.mem_iff_getElem.mp hlam_in_cand
      let l : Fin (sys_v.toSec5Standing hv_idx).candCount := ⟨l_nat, hl_lt⟩
      have hcand_l : (sys_v.toSec5Standing hv_idx).candLam l =
          Λ_d[idx_v.val + 1]'(by rw [hΛ_len]; exact Nat.succ_lt_succ idx_v.isLt) := by
        calc (sys_v.toSec5Standing hv_idx).candLam l
            = (candidates S.T (sys_v.toSec5Standing hv_idx).Λ)[l_nat]'hl_lt := rfl
          _ = Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) := hl_eq
          _ = Λ_d[idx_v.val + 1]'(by rw [hΛ_len]; exact Nat.succ_lt_succ idx_v.isLt) := by
              congr 1; exact hidx_val1.symm
      obtain ⟨hne_min, hlt_min⟩ := ord.h7.tr_sound hg hδ₀.1 (ord.lt_one_of_mem hδ₀)
        (ord.δ₀_le_tr hδ₀ hg) (ord.δ₀_le_deltaSix_KStar hδ₀ hg_le)
        (ord.δ₀_le_deltaSix_KStar hδ₀ hg1_le) (ord.ctow_sq_le hδ₀ hg1_le) (ord.ce_rpow_le hδ₀)
        hz₀V hz₀f T₀ hz'V hz'f hdist idx_v (ren idx_v.castSucc) (ren idx_v.succ) sys_v
        rfl rfl hviol_succ hret_v.1 hret_v.2 hv_idx l hcand_l
      refine ⟨l, ?_, hne_min, hlt_min⟩
      calc (sys_v.toSec5Standing hv_idx).candLam l
          = Λ_d[idx_v.val + 1]'(by rw [hΛ_len]; exact Nat.succ_lt_succ idx_v.isLt) := hcand_l
        _ = Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) := by congr 1
    obtain ⟨l, hl_eq, hne_min, hlt_min⟩ := step4
    -- Step 5 (Selection at `z'`): `l ≥ 2` (`1 ≤ l.val`) and any Theorem 7.3 extension at `ℬ̃_v`
    -- selects `i₀ ≤ l - 1`, strictly lowering `λ_{v+1}(z') < λ_{v+1}(z₀')`.
    have step5 :
        1 ≤ l.val ∧
        ∀ out0 : W7b.ExtStepCoreOut (W7b.towerRg N (g + 1))
            (ord.ops.F73 (ord.ops.Fren (ord.KStar g))) hv_idx sys_v_raw
            (ord.ops.κ_fn (ord.ops.Fren (ord.KStar g)))
            (ord.ops.C_E_fn (ord.ops.Fren (ord.KStar g))),
          out0.i₀.val ≤ l.val - 1 ∧
          out0.lamNext < Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) := by
      obtain ⟨j₀, hj₀_mem⟩ := hne_min
      have hl_pos : 1 ≤ l.val := by
        have := hlt_min j₀ hj₀_mem
        omega
      refine ⟨hl_pos, fun out0 => ?_⟩
      have hl_lt_cc : l.val < candidateCount S.T sys_v.Λ := l.isLt
      have hout0_le : out0.i₀.val ≤ l.val - 1 := by
        have hmin_pred : ∀ j ∈ (sys_v_raw.toSec5Standing hv_idx).candMinSet
            ⟨(l.val - 1) + 1, by
              change (l.val - 1) + 1 < candidateCount S.T sys_v.Λ
              omega⟩, j.val < (l.val - 1) + 1 := by
          intro j hj
          have hl_fin : (⟨(l.val - 1) + 1, by
              change (l.val - 1) + 1 < candidateCount S.T sys_v.Λ
              omega⟩ : Fin (sys_v.toSec5Standing hv_idx).candCount) = l :=
            Fin.ext (by change (l.val - 1) + 1 = l.val; omega)
          have heq_set : (sys_v_raw.toSec5Standing hv_idx).candMinSet
              ⟨(l.val - 1) + 1, by
                change (l.val - 1) + 1 < candidateCount S.T sys_v.Λ; omega⟩ =
              (sys_v.toSec5Standing hv_idx).candMinSet l :=
            congrArg (sys_v.toSec5Standing hv_idx).candMinSet hl_fin
          have hj' : j ∈ (sys_v.toSec5Standing hv_idx).candMinSet l := heq_set ▸ hj
          have hlt_j := hlt_min j hj'
          omega
        exact Fin.le_iff_val_le_val.mp (out0.crossing.2.1 ⟨l.val - 1, by
          change l.val - 1 < candidateCount S.T sys_v.Λ
          omega⟩ _ hmin_pred)
      have hlam_drop : out0.lamNext < Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) := by
        have hi₀_lt_cc : out0.i₀.val < candidateCount S.T sys_v.Λ := out0.i₀.isLt
        have hi₀_lt_l : (⟨out0.i₀.val, hi₀_lt_cc⟩ : Fin (candidateCount S.T sys_v.Λ)) <
            ⟨l.val, hl_lt_cc⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        have hsm := candidateLam_strictMono S.T sys_v.Λ hi₀_lt_l
        have heq_lhs : out0.lamNext = candidateLam S.T sys_v.Λ ⟨out0.i₀.val, hi₀_lt_cc⟩ := rfl
        have heq_rhs : candidateLam S.T sys_v.Λ ⟨l.val, hl_lt_cc⟩ =
            Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) := hl_eq
        rwa [← heq_lhs, heq_rhs] at hsm
      exact ⟨hout0_le, hlam_drop⟩
    -- Step 6 (T5: rebuild): apply Theorem 7.3 to `ℬ̃_v` and successively up to dimension `d`
    -- to build the full rebuilt chain `RC` of length `d` with dropped entry at `v`.
    have step6 :
        ∃ RC : RebuiltChain ord hδ₀ hz₀V hz₀f T₀ hz'V hz'f ren v hv_pos hv_le (n - S.q + 1),
          (∀ (i : ℕ) (hi : i < v),
            RC.Λ_k[i]'(by rw [RC.hΛ_len]; omega) =
              Λ_d[i]'(by rw [hΛ_len]; omega)) ∧
          RC.Λ_k[v]'(by rw [RC.hΛ_len]; exact Nat.lt_succ_of_le hv_le) <
            Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) := by
      have hg1_le : g + 1 ≤ N := Nat.succ_le_of_lt hg
      have hRg1_Icc : W7b.towerRg N (g + 1) ∈ Set.Icc (1 : ℝ) 2 := W7b.towerRg_mem_Icc hg1_le
      let RC0 := RebuiltChain.init ord hδ₀ hz₀V hz₀f T₀ hz'V hz'f ren v hv_pos hv_le hren_iv hsat_lt
      have hv_eq_idx1 : v = idx_v.val + 1 := by dsimp [idx_v]; omega
      have hvv : 0 = v - v := by omega
      let K_v := ord.ops.iterF73 (v - v) (ord.ops.Fren (ord.KStar g))
      have hK_v_eq : ord.ops.Fren (ord.KStar g) = K_v :=
        congrArg (fun j => ord.ops.iterF73 j (ord.ops.Fren (ord.KStar g))) hvv
      let sys_v_at_v : W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) S'_pt
          K_v (T₀.rank idx_v.castSucc) v :=
        trackedCast hK_v_eq rfl hv_eq_idx1.symm sys_v_raw
      have hKv_mem : K_v ∈ ord.frakK := by
        rw [← hK_v_eq]
        exact ord.ops.iterF73_Fren_mem_frakK S hg (lt_of_lt_of_le (by decide : 0 < 2) S.two_le_d)
      obtain ⟨out0_v, hiv0, _, _, _⟩ :=
        ord.exists_freshLink hδ₀ hz'V hz'f hKv_mem hv_le sys_v_at_v hRg1_Icc (g + 1)
      obtain ⟨out0_orig, hlam_eq0⟩ := extStep_cast_lam hK_v_eq
        (congrArg ord.ops.F73 hK_v_eq) rfl hv_eq_idx1.symm
        (by change idx_v.val + 1 ≤ n - S.q; exact hv_idx)
        (by change v ≤ n - S.q; exact hv_le)
        sys_v_raw sys_v_at_v rfl (congrArg ord.ops.κ_fn hK_v_eq)
        (congrArg ord.ops.C_E_fn hK_v_eq) out0_v
      have hlam_drop : out0_v.lamNext < Λ_d[v]'(by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le) := by
        rw [← hlam_eq0]
        exact (step5.2 out0_orig).2
      have hbuild : ∀ (r : ℕ) (hr : r ≤ n - S.q - v),
          ∃ (p_top : ℕ)
            (sys_top : W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) S'_pt
              (ord.ops.iterF73 ((v + 1 + r) - v) (ord.ops.Fren (ord.KStar g)))
              p_top (v + 1 + r))
            (RC : RebuiltChain ord hδ₀ hz₀V hz₀f T₀ hz'V hz'f ren v hv_pos hv_le (v + 1 + r)),
            RC.rank (v + r) = p_top ∧
            (RC.sys_raw ⟨v + r, by omega⟩).ψ = sys_top.ψ ∧
            (RC.sys_raw ⟨v + r, by omega⟩).rSys = sys_top.rSys ∧
            (RC.sys_raw ⟨v + r, by omega⟩).Pi = sys_top.Pi ∧
            (RC.sys_raw ⟨v + r, by omega⟩).Λ = sys_top.Λ ∧
            (Λ_d.take v ++ [out0_v.lamNext]) <+: RC.Λ_k := by
        intro r
        induction r with
        | zero =>
          intro _
          have hrs0 := RC0.retained_sys ⟨v - 1, by omega⟩ (by omega)
          have hrank0 : RC0.rank (v - 1) = T₀.rank idx_v.castSucc := hrs0.1
          have hψ0 : (RC0.sys_raw ⟨v - 1, by omega⟩).ψ = sys_v_at_v.ψ :=
            hrs0.2.1.trans (trackedCast_ψ hK_v_eq rfl hv_eq_idx1.symm sys_v_raw).symm
          have hrSys0 : (RC0.sys_raw ⟨v - 1, by omega⟩).rSys = sys_v_at_v.rSys :=
            hrs0.2.2.1.trans (trackedCast_rSys hK_v_eq rfl hv_eq_idx1.symm sys_v_raw).symm
          have hPi0 : (RC0.sys_raw ⟨v - 1, by omega⟩).Pi = sys_v_at_v.Pi :=
            hrs0.2.2.2.1.trans (trackedCast_Pi hK_v_eq rfl hv_eq_idx1.symm sys_v_raw).symm
          have hΛ0 : (RC0.sys_raw ⟨v - 1, by omega⟩).Λ = sys_v_at_v.Λ :=
            hrs0.2.2.2.2.trans (trackedCast_Λ hK_v_eq rfl hv_eq_idx1.symm sys_v_raw).symm
          let RC_v1 := RC0.snoc hv_le sys_v_at_v hrank0 hψ0 hrSys0 hPi0 hΛ0 out0_v hiv0
          let sys_v1 : W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) S'_pt
              (ord.ops.iterF73 ((v + 1 + 0) - v) (ord.ops.Fren (ord.KStar g)))
              out0_v.pPlus (v + 1 + 0) :=
            trackedCast
              (congrArg (fun j => ord.ops.iterF73 j _) (by omega : (v - v) + 1 = (v + 1 + 0) - v))
              rfl rfl (out0_v.pre.toTracked hiv0 out0_v.satX)
          have hRCv1_Λ : RC_v1.Λ_k = Λ_d.take v ++ [out0_v.lamNext] := rfl
          refine ⟨out0_v.pPlus, sys_v1, RC_v1, ?_, ?_, ?_, ?_, ?_, ⟨[], by simp [hRCv1_Λ]⟩⟩
          · dsimp [RC_v1, RebuiltChain.snoc]; split_ifs <;> first | (exfalso; omega) | rfl
          · dsimp [RC_v1, RebuiltChain.snoc, sys_v1]; split_ifs <;>
              first | (exfalso; omega) | exact (trackedCast_ψ _ _ _ _).trans (trackedCast_ψ _ _ _ _).symm
          · dsimp [RC_v1, RebuiltChain.snoc, sys_v1]; split_ifs <;>
              first | (exfalso; omega) | exact (trackedCast_rSys _ _ _ _).trans (trackedCast_rSys _ _ _ _).symm
          · dsimp [RC_v1, RebuiltChain.snoc, sys_v1]; split_ifs <;>
              first | (exfalso; omega) | exact (trackedCast_Pi _ _ _ _).trans (trackedCast_Pi _ _ _ _).symm
          · dsimp [RC_v1, RebuiltChain.snoc, sys_v1]; split_ifs <;>
              first | (exfalso; omega) | exact (trackedCast_Λ _ _ _ _).trans (trackedCast_Λ _ _ _ _).symm
        | succ r ih =>
          intro hr_succ
          have hr_lt : r < n - S.q - v := Nat.lt_of_succ_le hr_succ
          obtain ⟨p_curr, sys_curr, RC, hrank_eq, hψ_eq, hrSys_eq, hPi_eq, hΛ_eq, hpref⟩ :=
            ih hr_lt.le
          have hj_lt_d : (v + 1 + r) - v < S.d := by unfold W7b.standing.d; omega
          have hK_mem : ord.ops.iterF73 ((v + 1 + r) - v) (ord.ops.Fren (ord.KStar g)) ∈ ord.frakK :=
            ord.ops.iterF73_Fren_mem_frakK S hg hj_lt_d
          have hv_curr : v + 1 + r ≤ n - S.q := by omega
          obtain ⟨out, hiv, _, _, _⟩ :=
            ord.exists_freshLink hδ₀ hz'V hz'f hK_mem hv_curr sys_curr hRg1_Icc (g + 1)
          have hvr_fin : (⟨v + 1 + r - 1, by omega⟩ : Fin (v + 1 + r)) = ⟨v + r, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          let RC_next := RC.snoc hv_curr sys_curr
            (by rw [show v + 1 + r - 1 = v + r by omega]; exact hrank_eq)
            (by rw [hvr_fin]; exact hψ_eq) (by rw [hvr_fin]; exact hrSys_eq)
            (by rw [hvr_fin]; exact hPi_eq) (by rw [hvr_fin]; exact hΛ_eq) out hiv
          let sys_next : W7b.Tracked (W7b.towerRg S.NGammaVal (g + 1)) S'_pt
              (ord.ops.iterF73 ((v + 1 + (r + 1)) - v) (ord.ops.Fren (ord.KStar g)))
              out.pPlus (v + 1 + (r + 1)) :=
            trackedCast
              (congrArg (fun j => ord.ops.iterF73 j _)
                (by omega : ((v + 1 + r) - v) + 1 = (v + 1 + (r + 1)) - v))
              rfl rfl (out.pre.toTracked hiv out.satX)
          refine ⟨out.pPlus, sys_next, RC_next, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp [RC_next, RebuiltChain.snoc]; split_ifs <;> first | (exfalso; omega) | rfl
          · dsimp [RC_next, RebuiltChain.snoc, sys_next]; split_ifs <;>
              first | (exfalso; omega) | exact (trackedCast_ψ _ _ _ _).trans (trackedCast_ψ _ _ _ _).symm
          · dsimp [RC_next, RebuiltChain.snoc, sys_next]; split_ifs <;>
              first | (exfalso; omega) | exact (trackedCast_rSys _ _ _ _).trans (trackedCast_rSys _ _ _ _).symm
          · dsimp [RC_next, RebuiltChain.snoc, sys_next]; split_ifs <;>
              first | (exfalso; omega) | exact (trackedCast_Pi _ _ _ _).trans (trackedCast_Pi _ _ _ _).symm
          · dsimp [RC_next, RebuiltChain.snoc, sys_next]; split_ifs <;>
              first | (exfalso; omega) | exact (trackedCast_Λ _ _ _ _).trans (trackedCast_Λ _ _ _ _).symm
          · rcases hpref with ⟨tail, htail⟩
            refine ⟨tail ++ [out.lamNext], ?_⟩
            change (Λ_d.take v ++ [out0_v.lamNext]) ++ (tail ++ [out.lamNext]) =
              RC.Λ_k ++ [out.lamNext]
            rw [← _root_.List.append_assoc, htail]
      obtain ⟨_, _, RC_fin, _, _, _, _, _, hpref_fin⟩ := hbuild (n - S.q - v) le_rfl
      have hlen_eq : v + 1 + (n - S.q - v) = n - S.q + 1 := by omega
      let RC : RebuiltChain ord hδ₀ hz₀V hz₀f T₀ hz'V hz'f ren v hv_pos hv_le (n - S.q + 1) :=
        RC_fin.castK hlen_eq
      have hRC_Λ_eq : RC.Λ_k = RC_fin.Λ_k := RebuiltChain.castK_Λ_k hlen_eq RC_fin
      have hlist_get : ∀ {l₁ l₂ : _root_.List ℝ} (he : l₁ = l₂) (i : ℕ)
          (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
        intro l₁ l₂ he i h1 h2; subst he; rfl
      refine ⟨RC, fun i hi => ?_, ?_⟩
      · rcases hpref_fin with ⟨tail, htail⟩
        have heq_full : RC.Λ_k = (Λ_d.take v ++ [out0_v.lamNext]) ++ tail := hRC_Λ_eq.trans htail.symm
        have hlen_tv : (Λ_d.take v).length = v :=
          _root_.List.length_take_of_le (by rw [hΛ_len]; omega)
        have hi_tv : i < (Λ_d.take v).length := by omega
        have h1 := hlist_get heq_full i (by rw [RC.hΛ_len]; omega) (by simp [hlen_tv]; omega)
        rw [h1, _root_.List.getElem_append_left (by simp [hlen_tv]; omega),
          _root_.List.getElem_append_left hi_tv, _root_.List.getElem_take]
      · rcases hpref_fin with ⟨tail, htail⟩
        have heq_full : RC.Λ_k = (Λ_d.take v ++ [out0_v.lamNext]) ++ tail := hRC_Λ_eq.trans htail.symm
        have hlen_tv : (Λ_d.take v).length = v :=
          _root_.List.length_take_of_le (by rw [hΛ_len]; omega)
        have h1 := hlist_get heq_full v (by rw [RC.hΛ_len]; exact Nat.lt_succ_of_le hv_le)
          (by simp [hlen_tv])
        have hget_lhs : ((Λ_d.take v ++ [out0_v.lamNext]) ++ tail)[v]'(by simp [hlen_tv]) =
            out0_v.lamNext := by
          rw [_root_.List.getElem_append_left (by simp [hlen_tv]),
            _root_.List.getElem_append_right (by rw [hlen_tv])]
          simp [hlen_tv]
        rw [h1, hget_lhs]
        exact hlam_drop
    obtain ⟨RC, hΛ_prefix, hΛ_drop⟩ := step6
    -- Step 7 (Tower conditions, links `μ < v`): retained links satisfy `(TW2)`–`(TW4)` at `g + 1`.
    have step7 :
        ∀ (idx : Fin (n - S.q)) (hlt : idx.val + 1 < v),
          W7b.IsTowerLinkTW2 S.NGammaVal S.T (g + 1) (idx.val + 1)
            (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star (RC.Λ_k.take (idx.val + 1))
            (RC.sys_raw idx.castSucc).ψ (RC.sys_raw idx.succ).ψ
            (RC.H idx) (RC.E idx) (RC.E_inv idx)
            (RC.Θ_L idx) (RC.Θ_L_inv idx) (RC.Θ_R idx) (RC.Θ_R_inv idx)
            (RC.γ idx) (RC.κ idx) ∧
          W7b.IsTowerLinkTW3 (W7b.towerRg S.NGammaVal (g + 1)) (RC.rank idx.val) (idx.val + 1)
            (RC.Λ_k.take (idx.val + 1))
            (RC.sys_raw idx.castSucc).rSys (RC.sys_raw idx.succ).rSys
            (RC.sys_raw idx.castSucc).Pi (RC.sys_raw idx.succ).Pi
            (RC.H idx) (RC.γ idx) (RC.κ idx) ∧
          W7b.IsTowerLinkTW4 S'_pt (RC.Λ_k.take (idx.val + 1))
            (RC.Λ_k[idx.val + 1]'(by have := idx.isLt; rw [RC.hΛ_len]; omega))
            (RC.lam_prime idx) (RC.γ idx) := by
      intro idx hlt
      have hrl := RC.retained_link idx hlt
      have hrs0 := RC.retained_sys idx.castSucc (by change idx.val < v; omega)
      have hrs1 := RC.retained_sys idx.succ hlt
      let idx_t0 : Fin (n - S_pt.q + 1) :=
        ⟨idx.val, by have := idx.isLt; change idx.val < n - S.q + 1; omega⟩
      have htake : RC.Λ_k.take (idx.val + 1) = Λ_d.take (idx.val + 1) := by
        have htw0 : (RC.sys_raw idx.castSucc).Λ = RC.Λ_k.take (idx.val + 1) := RC.tw1 idx.castSucc
        have hren0 : (RC.sys_raw idx.castSucc).Λ = (ren idx.castSucc).pre.Λ := hrs0.2.2.2.2
        have hpre0 : (ren idx.castSucc).pre.Λ = (T₀.sys idx_t0).Λ := (ren idx.castSucc).pre_Λ
        have ht0 : (T₀.sys idx_t0).Λ = Λ_d.take (idx.val + 1) := T₀.tw1_multitype idx_t0
        exact ((htw0.symm.trans hren0).trans hpre0).trans ht0
      have hret := ord.retainedLink_tw2_tw3 hδ₀ hz₀V hz₀f hg T₀ hz'V hz'f idx
        (ren idx.castSucc) (ren idx.succ)
      refine ⟨?_, ?_, ?_⟩
      · rw [hrl.1, hrl.2.1, hrl.2.2.1, hrl.2.2.2.1, hrl.2.2.2.2.1, hrl.2.2.2.2.2.1,
          hrl.2.2.2.2.2.2.1, hrl.2.2.2.2.2.2.2.1, hrl.2.2.2.2.2.2.2.2.1]
        exact tw2_congr_params hret.1 rfl htake.symm hrs0.2.1.symm hrs1.2.1.symm
      · rw [hrl.1, hrl.2.2.2.2.2.2.2.1, hrl.2.2.2.2.2.2.2.2.1]
        exact tw3_congr_params hret.2 hrs0.1.symm rfl htake.symm hrs0.2.2.1.symm
          hrs1.2.2.1.symm hrs0.2.2.2.1.symm hrs1.2.2.2.1.symm
      · have hget : RC.Λ_k[idx.val + 1]'(by have := idx.isLt; rw [RC.hΛ_len]; omega) =
            Λ_d[idx.val + 1]'(by have := idx.isLt; rw [hΛ_len]; omega) :=
          hΛ_prefix (idx.val + 1) hlt
        rw [hrl.2.2.2.2.2.2.2.1, hrl.2.2.2.2.2.2.2.2.2]
        exact tw4_congr_params
          { mem_GammaT := (T₀.tw4 idx).mem_GammaT
            lam_lt := (T₀.tw4 idx).lam_lt
            lam_le_T := (T₀.tw4 idx).lam_le_T
            γ_eq := (T₀.tw4 idx).γ_eq }
          htake.symm hget.symm
    -- Step 8 (Tower conditions, links `μ ≥ v`): fresh links from Theorem 7.3 satisfy `(TW2)`–`(TW4)`.
    have step8 :
        ∀ (idx : Fin (n - S.q)) (hge : v ≤ idx.val + 1),
          W7b.IsTowerLinkTW2 S.NGammaVal S.T (g + 1) (idx.val + 1)
            (ord.Ctow (g + 1)) ord.C_E_star ord.κ_star (RC.Λ_k.take (idx.val + 1))
            (RC.sys_raw idx.castSucc).ψ (RC.sys_raw idx.succ).ψ
            (RC.H idx) (RC.E idx) (RC.E_inv idx)
            (RC.Θ_L idx) (RC.Θ_L_inv idx) (RC.Θ_R idx) (RC.Θ_R_inv idx)
            (RC.γ idx) (RC.κ idx) ∧
          W7b.IsTowerLinkTW3 (W7b.towerRg S.NGammaVal (g + 1)) (RC.rank idx.val) (idx.val + 1)
            (RC.Λ_k.take (idx.val + 1))
            (RC.sys_raw idx.castSucc).rSys (RC.sys_raw idx.succ).rSys
            (RC.sys_raw idx.castSucc).Pi (RC.sys_raw idx.succ).Pi
            (RC.H idx) (RC.γ idx) (RC.κ idx) ∧
          W7b.IsTowerLinkTW4 S'_pt (RC.Λ_k.take (idx.val + 1))
            (RC.Λ_k[idx.val + 1]'(by have := idx.isLt; rw [RC.hΛ_len]; omega))
            (RC.lam_prime idx) (RC.γ idx) := by
      intro idx hge
      rcases RC.fresh_link idx hge with
        ⟨p₀, sys₀, out, hr₀, hψ₀, hrSys₀, hPi₀, hΛ₀, hr₁, hψ₁, hrSys₁, hPi₁, hΛ₁,
          hH, hE, hEinv, hΘL, hΘLinv, hΘR, hΘRinv, hγ, hκ, hlp⟩
      let K_curr := ord.ops.iterF73 ((idx.val + 1) - v) (ord.ops.Fren (ord.KStar g))
      have hK_mem : K_curr ∈ ord.frakK := by
        refine ord.ops.iterF73_Fren_mem_frakK S hg ?_
        unfold W7b.standing.d
        have := idx.isLt
        omega
      have hCtow : 0 ≤ ord.Ctow (g + 1) :=
        (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S (g + 1))).le
      have hΛ_eq : sys₀.Λ = RC.Λ_k.take (idx.val + 1) := by
        have htw0 : (RC.sys_raw ⟨idx.val, by have := idx.isLt; omega⟩).Λ = RC.Λ_k.take (idx.val + 1) :=
          RC.tw1 idx.castSucc
        rw [← hΛ₀, htw0]
      have hget : RC.Λ_k[idx.val + 1]'(by have := idx.isLt; rw [RC.hΛ_len]; omega) =
          out.lamNext := by
        have htw1 : (RC.sys_raw ⟨idx.val + 1, by have := idx.isLt; omega⟩).Λ =
            RC.Λ_k.take (idx.val + 2) := RC.tw1 idx.succ
        have h1 : RC.Λ_k.take (idx.val + 2) = RC.Λ_k.take (idx.val + 1) ++ [out.lamNext] := by
          rw [← htw1, hΛ₁, out.pre_Λ, hΛ_eq]; rfl
        have h2 : RC.Λ_k.take (idx.val + 2) =
            RC.Λ_k.take (idx.val + 1) ++
              [RC.Λ_k[idx.val + 1]'(by have := idx.isLt; rw [RC.hΛ_len]; omega)] :=
          (_root_.List.take_append_getElem (by have := idx.isLt; rw [RC.hΛ_len]; omega)).symm
        have h3 := _root_.List.append_cancel_left (h2.symm.trans h1)
        simpa using h3
      refine ⟨?_, ?_, ?_⟩
      · rw [hH, hE, hEinv, hΘL, hΘLinv, hΘR, hΘRinv, hγ, hκ]
        exact tw2_congr_params
          (out.toTW2 S.NGammaVal (g + 1) hCtow (ord.ops.le_C_E_star S hK_mem)
            (ord.ops.κ_star_le S hK_mem))
          rfl hΛ_eq hψ₀.symm hψ₁.symm
      · rw [hH, hγ, hκ]
        exact tw3_congr_params out.tw3 hr₀.symm rfl hΛ_eq hrSys₀.symm hrSys₁.symm
          hPi₀.symm hPi₁.symm
      · rw [hγ, hlp]
        exact tw4_congr_params out.toTW4 hΛ_eq hget.symm
    -- Step 9 (`(TW1)`): all levels have package `≤ K^*(g + 1)` on `P_{R_{g+1}}`, forming `T'`.
    have step9 :
        ∃ T' : ord.TowerAt hδ₀ z' hz'V hz'f (g + 1) RC.Λ_k, True := by
      have hg1_le : g + 1 ≤ N := Nat.succ_le_of_lt hg
      refine ⟨
        { hg := hg1_le
          hCtow_nonneg := (lt_of_lt_of_le zero_lt_one (ord.ops.one_le_Ctow S (g + 1))).le
          hCE_pos := ord.ops.C_E_star_pos S
          hκ_star := ord.ops.κ_star_mem_Ioc S
          hΛ_d_mem := RC.hΛ_mem
          hΛ_d_len := RC.hΛ_len
          rank := fun m => RC.rank m.val
          sys := fun m =>
            (RC.sys_raw m).mono_package
              (ord.ops.dominates_KStar_succ S g (by
                unfold W7b.standing.d
                have hm := m.isLt
                change m.val < n - S.q + 1 at hm
                omega))
          tw1_multitype := fun m => RC.tw1 m
          H := RC.H
          E := RC.E
          E_inv := RC.E_inv
          Θ_L := RC.Θ_L
          Θ_L_inv := RC.Θ_L_inv
          Θ_R := RC.Θ_R
          Θ_R_inv := RC.Θ_R_inv
          γ := RC.γ
          κ := RC.κ
          lam_prime := RC.lam_prime
          tw2 := fun idx =>
            if h : idx.val + 1 < v then (step7 idx h).1 else (step8 idx (not_lt.mp h)).1
          tw3 := fun idx =>
            if h : idx.val + 1 < v then (step7 idx h).2.1 else (step8 idx (not_lt.mp h)).2.1
          tw4 := fun idx =>
            if h : idx.val + 1 < v then (step7 idx h).2.2 else (step8 idx (not_lt.mp h)).2.2 },
        trivial⟩
    obtain ⟨T', _⟩ := step9
    -- Step 10: `Λ_d(z') < Λ_d(z₀')` in case T3–T5, hence `Λ_d' ≤ Λ_d` and equality is impossible.
    have step10 : RC.Λ_k < Λ_d := by
      rw [Catlin.Cited.listLex_iff]
      refine Or.inr ⟨v, by rw [RC.hΛ_len]; exact Nat.lt_succ_of_le hv_le,
        by rw [hΛ_len]; exact Nat.lt_succ_of_le hv_le, hΛ_prefix, hΛ_drop⟩
    exact ⟨RC.Λ_k, T', step10.le, fun heq => False.elim ((ne_of_lt step10) heq)⟩

end Catlin.C87
