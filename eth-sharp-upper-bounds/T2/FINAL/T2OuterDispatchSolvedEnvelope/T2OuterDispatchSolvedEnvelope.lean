import T2OuterDispatchAdaptiveShared
import T2OuterDispatchBasisMeasuredBytes
import T2OuterDispatchBasisRatePoly
import T2OuterDispatchBasisMenuRates
import T2TannerBasisMenus
import T2OuterDispatchTrialRealRate


set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 MainSparse NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryLocal
open SharpUpper.Canonical (pair_length)
open SharpETH (generalScale)
open CanonicalIngress (generalScale_nonneg)

local infixl:65 " +ᵖ " => ResourcePoly.plus
local infixl:70 " *ᵖ " => ResourcePoly.times
local notation "⟦" x "⟧" => ResourcePoly.constant x
private abbrev P1 : ResourcePoly := .len

def actualTannerEnvelopePoly (k : Nat) : ResourcePoly :=
  ⟦8192⟧ *ᵖ .power (tannerControllerPoly k +ᵖ tannerMPoly k +ᵖ tannerBPoly k +ᵖ ⟦1⟧) 3

def tannerInnerChargePoly (r : ActualTannerInnerBudget) : ResourcePoly :=
  ⟦r.A⟧ *ᵖ .power (P1 +ᵖ ⟦1⟧) r.a +ᵖ
  ⟦r.K⟧ *ᵖ .power (P1 +ᵖ P1 +ᵖ ⟦1⟧) r.h +ᵖ
  ⟦r.L⟧ *ᵖ .power (P1 +ᵖ ⟦1⟧) r.b +ᵖ
  ⟦116⟧ *ᵖ (P1 +ᵖ ⟦1⟧) +ᵖ ⟦28⟧ *ᵖ
    (⟦r.C⟧ *ᵖ .power (P1 +ᵖ ⟦4⟧) r.e +ᵖ ⟦r.M⟧ *ᵖ .power (⟦4⟧ *ᵖ P1 +ᵖ P1 +ᵖ ⟦3⟧) r.f)
  +ᵖ ⟦2⟧

def tannerOuterChargePoly (r : ActualTannerSearchBudget) : ResourcePoly :=
  let p := ⟦r.A⟧ *ᵖ .power (P1 +ᵖ ⟦1⟧) r.a
  let σ := ⟦6⟧ *ᵖ P1 +ᵖ ⟦4⟧ +ᵖ P1 +ᵖ ⟦4⟧
  let f := ⟦r.K⟧ *ᵖ .power (P1 +ᵖ P1 +ᵖ ⟦1⟧) r.h
  let x := ⟦r.X⟧ *ᵖ .power (P1 +ᵖ ⟦1⟧) r.x
  let e := ⟦r.C⟧ *ᵖ .power (σ +ᵖ ⟦4⟧) r.e
  let y := ⟦r.Y⟧ *ᵖ .power (P1 +ᵖ ⟦1⟧) r.y
  x +ᵖ f +ᵖ y +ᵖ ⟦2⟧ +ᵖ ⟦116⟧ *ᵖ (σ +ᵖ ⟦1⟧) +ᵖ
    ⟦28⟧ *ᵖ (e +ᵖ (p +ᵖ ⟦2⟧ +ᵖ ⟦r.L*2^r.b⟧ +ᵖ tannerInnerChargePoly r.core))

theorem tanner_outer_charge_poly_eval (r : ActualTannerSearchBudget) (n : Nat) :
    (tannerOuterChargePoly r).eval n = t2OuterRatePoly r n := by
  rfl

theorem packed_tanner_rate_at_actual_width (k : Nat) (x : Legal (k:=k))
    (hk : 0<k) (scope : InScope x) (p : LeafBypass.Continue (normalized x.leafDecode))
    (r : ActualTannerSearchBudget) :
    let s := actualTannerLeaf x p
    let n := x.vars
    let z := (actualTannerEnvelopePoly k).eval (n+1)
    let b := 2^(tannerMenusCoeff k*(senderLog n)^(8*(k-1)+6))
    let a := (tannerOuterChargePoly r).eval z
    r.graphTime k s≤ (b+1)*(b+1)*a ∧ r.localTime k s≤ (b+1)*(b+1)*a ∧
    r.graphSpace k s≤ a ∧ r.localSpace k s≤ a := by
  intro s n z b a
  have q := seed_payloads_fit k hk x scope p
  have src : (leafWire s).length≤ seedWidth k n := (Nat.le_add_right _ _).trans q
  have density := actual_plan_measured_density k hk x scope p
  have md : s.m≤ n*certifiedB k n := by
    change s.m≤ (chargedLeafPlan x p).table.n*(chargedLeafPlan x p).B
    rw [←terminal_bank_m x p]
    exact density
  have m := tanner_m_poly k n s.m md
  have B := tanner_B_poly k n
  have H := t2_packed_tanner_search_file_envelope k s _ _ _ src m B
  change T2TannerFileEnvelope _ _ _ _ z _ _ ∧ T2TannerFileEnvelope _ _ _ _ z _ _ at H
  obtain ⟨G,L⟩ := H
  let g := actualGraphReference k s
  let l := actualLocalReference k s
  let ng := (canonicalGraphSearch k).limit s
  let nl := (canonicalLocalSearch k).limit s
  let ig := g.graphInner.packed.state.limit
  let il := l.localInner.packed.state.limit
  have coeff := actual_tanner_nested_menu_bound s.property.2
    (show 0<s.B k by unfold TannerLeaf.B certifiedB occurrenceCap; positivity)
  have both : ng*ig+nl*il≤ b := by
    trans 2^((degreeBound s.m (s.B k)+1)*(degreeBound s.m (s.B k)+logSize s.m+1)+1)
    · exact coeff
    · exact Nat.pow_le_pow_right (by decide) (tanner_menu_exp_polylog k n s.m md)
  have gp : 1≤ ng := Nat.two_pow_pos _
  have lp : 1≤ nl := Nat.two_pow_pos _
  have ip : 1≤ ig := Nat.two_pow_pos _
  have jp : 1≤ il := Nat.two_pow_pos _
  have ngb : ng≤ b :=
    (by simpa using Nat.mul_le_mul_left ng ip : ng≤ ng*ig) |>.trans ((Nat.le_add_right _ _).trans both)
  have nlb : nl≤ b :=
    (by simpa using Nat.mul_le_mul_left nl jp : nl≤ nl*il) |>.trans ((Nat.le_add_left _ _).trans both)
  have igb : ig≤ b :=
    (by simpa using Nat.mul_le_mul_right ig gp : ig≤ ng*ig) |>.trans ((Nat.le_add_right _ _).trans both)
  have ilb : il≤ b :=
    (by simpa using Nat.mul_le_mul_right il lp : il≤ nl*il) |>.trans ((Nat.le_add_left _ _).trans both)
  have R (o i : Nat) (ho : o≤ b) (hi : i≤ b) :
      T2TannerEnvelopeClock r z o i≤ (b+1)*(b+1)*a := by
    rw [show a=(tannerOuterChargePoly r).eval z from rfl, tanner_outer_charge_poly_eval]
    exact (t2_tanner_outer_rate_majorized r z o i).1.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ ho) (Nat.succ_le_succ hi)))
  have W : T2TannerEnvelopeSpace r z≤ a := by
    rw [show a=(tannerOuterChargePoly r).eval z from rfl, tanner_outer_charge_poly_eval]
    exact (t2_tanner_outer_rate_majorized r z ng ig).2
  exact ⟨(t2_tanner_nested_clock_under_envelope r _ _ _ _ z _ _ G).trans (R ng ig ngb igb),
    (t2_tanner_nested_clock_under_envelope r _ _ _ _ z _ _ L).trans (R nl il nlb ilb),
    (t2_tanner_nested_space_under_envelope r _ _ _ _ z _ _ G).trans W,
    (t2_tanner_nested_space_under_envelope r _ _ _ _ z _ _ L).trans W⟩

#print axioms tanner_outer_charge_poly_eval
#print axioms packed_tanner_rate_at_actual_width
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer


set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 MainSparse NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryLocal
open SharpETH (generalScale)
open CanonicalIngress (generalScale_nonneg)

local infixl:65 " +ᵖ " => ResourcePoly.plus
local infixl:70 " *ᵖ " => ResourcePoly.times
local notation "⟦" x "⟧" => ResourcePoly.constant x

def actualTannerAssemblyPoly (k : Nat) (F : BasisTannerTariff) : ResourcePoly :=
  let z := actualTannerEnvelopePoly k
  let a := tannerAddrPoly k
  let r := ⟦10⟧ *ᵖ (z +ᵖ a +ᵖ ⟦1⟧)
  ⟦F.A⟧ *ᵖ .power r F.a +ᵖ ⟦F.B⟧ *ᵖ .power r F.b +ᵖ
    ⟦F.C⟧ *ᵖ .power r F.c +ᵖ ⟦F.V⟧ *ᵖ .power r F.v +ᵖ ⟦2⟧

theorem actual_basis_frame_caps (k : Nat) (hk : 0<k) (x : Legal (k:=k)) (scope : InScope x)
    (p : LeafBypass.Continue (normalized x.leafDecode)) :
    let l := actualTannerLeaf x p
    let s := measuredLaunch k l
    let h := canonicalWitness k l
    let z := (actualTannerEnvelopePoly k).eval (x.vars+1)
    let a := (tannerAddrPoly k).eval (x.vars+1)
    let r := 10*(z+a+1)
    (leafWire l).length+h.graphBytes.length+1≤ r ∧
      h.leafGraph.length+h.localBytes.length+1≤ r ∧
      s.raw.length+h.raw.length+1≤ r ∧ s.prep.raw.length+1≤ r := by
  intro l s h z a r
  have full := seed_payloads_fit k hk x scope p
  have L : (leafWire l).length≤ seedWidth k x.vars := (Nat.le_add_right _ _).trans full
  have m := actual_plan_measured_density k hk x scope p
  have md : l.m≤ x.vars*certifiedB k x.vars := by
    change l.m≤ (chargedLeafPlan x p).table.n*(chargedLeafPlan x p).B
    rw [←terminal_bank_m x p]
    exact m
  have b := tanner_B_poly k x.vars
  have m' := tanner_m_poly k x.vars l.m md
  have T := t2_tanner_dimension_upper k l _ _ _ L m' b
  let t := seedWidth k x.vars+(tannerMPoly k).eval (x.vars+1)+(tannerBPoly k).eval (x.vars+1)+1
  have tz : t*t≤ z := by
    change t*t≤ 8192*t^3
    rw [←pow_two]
    have h1 : 1≤ t := by dsimp [t]; omega
    have h := Nat.pow_le_pow_right h1 (show 2≤ 3 by decide)
    omega
  change (leafWire l).length≤ t ∧ _ at T
  have t1 : 1≤ t := by dsimp [t]; omega
  have ts : t≤ t*t := by simpa using Nat.mul_le_mul_left t t1
  have src : (leafWire l).length≤ z := T.1.trans (ts.trans tz)
  obtain ⟨g,l',fl,w⟩ := t2_tanner_witness_bytes h
  have ga : h.graphBytes.length≤ z := by
    rw [g]
    change degree l.m (l.B k)*dimension l.m (l.B k)≤ z
    exact (Nat.mul_le_mul T.2.2.1 T.2.1).trans tz
  have la : h.localBytes.length≤ z := by
    rw [l']
    change localRows l.m (l.B k)*degree l.m (l.B k)≤ z
    exact (Nat.mul_le_mul T.2.2.2.1 T.2.2.1).trans tz
  have ra : s.addr≤ a := by
    change distanceDenom l.m (certifiedB k x.vars)*(Nat.log 2 (2*l.m)+1)≤ a
    have logz : Nat.log 2 (2*l.m)+1≤ 2*(tannerMPoly k).eval (x.vars+1)+1 :=
      Nat.add_le_add_right ((Nat.log_le_self 2 _).trans (Nat.mul_le_mul_left _ m')) 1
    change _≤ (tannerSlotPoly k).eval (x.vars+1)*(2*(tannerMPoly k).eval (x.vars+1)+1)+1
    exact (Nat.mul_le_mul (tanner_slot_poly k _ _ md) logz).trans (Nat.le_succ _)
  obtain ⟨raw,pr⟩ := t2_tanner_basis_frame_bytes s
  have srcH : (leafWire h.leaf).length ≤ z := src
  have wr : h.raw.length≤ 5*z+2 := by rw [w,←g,←l']; omega
  have fr : h.leafGraph.length≤ 3*z+1 := by rw [fl,←g]; omega
  change (leafWire l).length+h.graphBytes.length+1≤ 10*(z+a+1) ∧
      h.leafGraph.length+h.localBytes.length+1≤ 10*(z+a+1) ∧
      s.raw.length+h.raw.length+1≤ 10*(z+a+1) ∧ s.prep.raw.length+1≤ 10*(z+a+1)
  have srcS : (leafWire s.leaf).length ≤ z := src
  have wt : (canonicalWitness k s.leaf).raw.length ≤ 5*z+2 := wr
  rw [raw,pr]
  change _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ 2*s.addr+1+h.raw.length+1≤ _
  omega

def actualTannerTariffPoly (k : Nat) (F : BasisTannerTariff) : ResourcePoly :=
  actualTannerAssemblyPoly k F +ᵖ
    ResourcePoly.comp (actualTannerEnvelopePoly k) (tannerOuterChargePoly F.graph) +ᵖ
    ResourcePoly.comp (actualTannerEnvelopePoly k) (tannerOuterChargePoly F.local_)

def actualTannerTariffWork (k : Nat) (F : BasisTannerTariff) (n : Nat) : Nat :=
  let b : Nat := 2^(tannerMenusCoeff k*(senderLog n)^(8*(k-1)+6))
  (b+1)*(b+1)*(actualTannerTariffPoly k F).eval (n+1)

def actualTannerTariffSpace (k : Nat) (F : BasisTannerTariff) (n : Nat) : Nat :=
  (actualTannerTariffPoly k F).eval (n+1)

theorem actual_tanner_tariffs_from_packed_bytes (k : Nat) (hk : 0<k) (F : BasisTannerTariff) :
    BasisTariffOnLeaves k F (actualTannerTariffWork k F) (actualTannerTariffSpace k F) := by
  intro x scope p
  let s := measuredLaunch k (actualTannerLeaf x p)
  let h := canonicalWitness k s.leaf
  let N := x.vars+1
  let z := (actualTannerEnvelopePoly k).eval N
  let a := (tannerAddrPoly k).eval N
  let r := 10*(z+a+1)
  let b : Nat := 2^(tannerMenusCoeff k*(senderLog x.vars)^(8*(k-1)+6))
  let u := (tannerOuterChargePoly F.graph).eval z
  let v := (tannerOuterChargePoly F.local_).eval z
  let P := F.A*((leafWire s.leaf).length+h.graphBytes.length+1)^F.a
  let Q := F.B*(h.leafGraph.length+h.localBytes.length+1)^F.b
  let R := F.C*(s.raw.length+h.raw.length+1)^F.c
  let S := F.V*(s.prep.raw.length+1)^F.v
  obtain ⟨aP,aQ,aR,aS⟩ := actual_basis_frame_caps k hk x scope p
  have PP : P≤ F.A*r^F.a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aP _)
  have QQ : Q≤ F.B*r^F.b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aQ _)
  have RR : R≤ F.C*r^F.c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aR _)
  have SS : S≤ F.V*r^F.v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aS _)
  have cg := (packed_tanner_rate_at_actual_width k x hk scope p F.graph).1
  have cl := (packed_tanner_rate_at_actual_width k x hk scope p F.local_).2.1
  have wg := (packed_tanner_rate_at_actual_width k x hk scope p F.graph).2.2.1
  have wl := (packed_tanner_rate_at_actual_width k x hk scope p F.local_).2.2.2
  change F.graph.graphTime k s.leaf≤ (b+1)*(b+1)*u at cg
  change F.local_.localTime k s.leaf≤ (b+1)*(b+1)*v at cl
  change F.graph.graphSpace k s.leaf≤ u at wg
  change F.local_.localSpace k s.leaf≤ v at wl
  let J := F.A*r^F.a+F.B*r^F.b+F.C*r^F.c+F.V*r^F.v+2
  have eval : (actualTannerTariffPoly k F).eval N = J+u+v := by
    unfold actualTannerTariffPoly
    simp only [ResourcePoly.eval,ResourcePoly.eval_comp]
    rfl
  change R+(P+F.graph.graphTime k s.leaf+1+(Q+F.local_.localTime k s.leaf))+1+S≤
      (b+1)*(b+1)*(actualTannerTariffPoly k F).eval N ∧
    max (R+max (P+F.graph.graphSpace k s.leaf) (Q+F.local_.localSpace k s.leaf)) S≤
      (actualTannerTariffPoly k F).eval N
  rw [eval]
  constructor
  · have bb : 1 ≤ b+1 := Nat.succ_le_succ (Nat.zero_le _)
    have bp : 1 ≤ (b+1)*(b+1) := Nat.mul_le_mul bb bb
    have bj : J ≤ (b+1)*(b+1)*J := calc
      _ = 1*J := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right J bp
    have prep : R+P+1+Q+1+S ≤ J := by dsimp [J]; omega
    calc
      _ = (R+P+1+Q+1+S)+F.graph.graphTime k s.leaf+F.local_.localTime k s.leaf := by omega
      _ ≤ ((b+1)*(b+1)*J)+((b+1)*(b+1)*u)+((b+1)*(b+1)*v) :=
        Nat.add_le_add (Nat.add_le_add (prep.trans bj) cg) cl
      _ = _ := by ring
  · have max_ : max (P+F.graph.graphSpace k s.leaf) (Q+F.local_.localSpace k s.leaf)≤ P+Q+u+v := by
      apply max_le <;> omega
    apply max_le <;> (dsimp [J]; omega)

theorem actual_tanner_tariffs_are_sharp (k : Nat) (F : BasisTannerTariff) :
    ∃ A a B b : Nat, ∃ C : ℝ, 0≤ C ∧
      (∀ n≥ 20, (actualTannerTariffWork k F n:ℝ)≤ (A:ℝ)*((n:ℝ)+1)^a*(2:ℝ)^(C*generalScale n)) ∧
      (∀ n≥ 20, actualTannerTariffSpace k F n≤ B*(n+1)^b) := by
  obtain ⟨A,a,poly⟩ := (actualTannerTariffPoly k F).polynomial
  obtain ⟨C,hC,logs⟩ := literal_trial_scale (tannerMenusCoeff k) (8*(k-1)+6)
  refine ⟨4*A,a,A,a,2*C,mul_nonneg (by norm_num) hC,?_,?_⟩
  · intro n hn
    let b : Nat := 2^(tannerMenusCoeff k*(senderLog n)^(8*(k-1)+6))
    let p := (actualTannerTariffPoly k F).eval (n+1)
    let G := generalScale n
    let E := (2:ℝ)^(C*G)
    have bE : (b:ℝ)≤ E := logs n _ hn le_rfl
    have E1 : 1≤ E := Real.one_le_rpow (by norm_num) (mul_nonneg hC (generalScale_nonneg hn))
    have b1 : (b:ℝ)+1≤ 2*E := by linarith
    have pp : (p:ℝ)≤ (A:ℝ)*((n:ℝ)+1)^a := by
      exact_mod_cast poly (n+1) (Nat.succ_le_succ (Nat.zero_le _))
    change (((b+1)*(b+1)*p:Nat):ℝ)≤ _
    push_cast
    calc
      _ ≤ (2*E)*(2*E)*((A:ℝ)*((n:ℝ)+1)^a) := by gcongr
      _ = _ := by
        have hp : E*E=(2:ℝ)^(2*C*G) := by
          dsimp [E]; rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring
        rw [show (2*E)*(2*E)*((A:ℝ)*((n:ℝ)+1)^a) = ((4:ℝ)*A)*((n:ℝ)+1)^a*(E*E) by ring, hp]
  · intro n _
    exact poly (n+1) (Nat.succ_le_succ (Nat.zero_le _))

#print axioms actual_basis_frame_caps
#print axioms actual_tanner_tariffs_from_packed_bytes
#print axioms actual_tanner_tariffs_are_sharp
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer


set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace SharpETH.Ordinary
open Paper7 NativeDfsControl Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open SharpETH.HighLaunch
open SharpETH.Compact (lowBits)
open SharpETH.Compact.NativeSourceCount (sourceCount)

/-- The only remaining algorithmic premise is a charged literal dense mode
routine on the truly reached residual files beyond the chosen cutoff. The
Tanner constructor is fixed, and all its time and space envelopes come from
its raw graph/local ranked searches and exact packed export. -/
theorem t2_both_at_cutoff_from_reached_residual_only (k : Nat) (hk : 2≤ k) (N : Nat) (minN : 20≤ N)
    (D : Decider) (d : Fin D.k)
    (T W : BareParityInput → Nat) (c : ℝ) (hc : 0≤ c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → N≤ x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → W x≤ V*(x.file.length+1)^v)
    (kernel : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → N≤ x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t≤ T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) (x.scoped.launch.modeQuery (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (sourceCount (x.scoped.launch.modeQuery (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ Z : Routine, SharpCountsBoth k Z := by
  obtain ⟨F,run⟩ := t2_both_from_fixed_basis_at_cutoff k hk N minN D d T W c hc U u V v tcap wcap kernel
  obtain ⟨A,a,B,b,C,hc',time,space⟩ := actual_tanner_tariffs_are_sharp k F
  exact run (actualTannerTariffWork k F) (actualTannerTariffSpace k F) A a B b C hc'
    (actual_tanner_tariffs_from_packed_bytes k (by omega) F) time space

#print axioms t2_both_at_cutoff_from_reached_residual_only
end SharpETH.Ordinary