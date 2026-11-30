import T2OuterDispatchReachDomain
import T2OuterDispatchIntegratedJoin
import T2OuterDispatchMeasured
import GeneralSharpScale
import T2OuterDispatchPhysicalQueryEnvelope
import T2OuterDispatchDensity
import T2OuterDispatchQueryPoly
import T2UniformResourceCombined
import SharpFlowerOuterRate
import T2OuterDispatchControllerPoly
import T2TannerBasisFullCharge
import T2OuterDispatchAggregate
import T2OuterDispatchTrialPolylog
import T2OuterDispatchTrialRealRate
import T2UniformResourceSize
import NativeModeCombineAdaptiveCutoff


set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 MainSparse NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.GeneralSender.ClauseBank
open NativeDfsLeaf.MaskFile (mask)

def ChargedSeedOnLeaves (k : Nat) (S : Decider) (ss : Fin S.k)
    (ST SW : Nat → Nat) : Prop :=
  ∀ (x : Legal (k:=k)), InScope x →
    ∀ (pos : LeafBypass.Continue (normalized x.leafDecode)),
      let leaf := actualTannerLeaf x pos
      ∃ t ≤ ST x.vars, FileCall.Returns S ss (Fields.word (leafWire leaf))
        (Fields.word ((measuredSeed k leaf).frame k).encode) t (SW x.vars)

def ChargedRawOnLeaves (k : Nat) (D : Decider) (d : Fin D.k) (T W : Nat → Nat) : Prop :=
  ∀ (x : Legal (k:=k)), InScope x →
    ∀ (pos : LeafBypass.Continue (normalized x.leafDecode)),
      let s := chargedLeafPlan x pos
      (∀ j : Fin (3*s.table.n), ∀ i : Fin s.limit,
        let a := activeAt s j i
        RawParityFileLaw D d (withBasisScore a.request a.frames) (T x.vars) (W x.vars)) ∧
      RawParityFileLaw D d (withBasisFinal s.final s.final.selectedRows) (T x.vars) (W x.vars)

def LeafChargeMajorizes (k : Nat) (R : GreedyTariff)
    (ST SW T W DT DW : Nat → Nat) : Prop :=
  ∀ (x : Legal (k:=k)), InScope x → ∀ pos : LeafBypass.Continue (normalized x.leafDecode),
    let s := chargedLeafPlan x pos
    ST x.vars+1+R.clock s (fun _ _=>T x.vars) (T x.vars) ≤ DT x.vars ∧
    max (SW x.vars) (R.room s (fun _ _=>W x.vars) (W x.vars)) ≤ DW x.vars

/-- A genuine typed instance of the official-integration shell's
`senderLeafLaw`, under real capped seed and raw-parity file calls and a
numerical budget only. Solver selection is independent of the input.
The raw-parity callback may be the unified large/small route but is not
assumed to exist merely from its input/output specification. -/
theorem sender_law_from_charged_files (k : Nat) (S : Decider) (ss : Fin S.k)
    (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ R : GreedyTariff,
      ∀ ST SW T W DT DW : Nat → Nat,
      ChargedSeedOnLeaves k S ss ST SW → ChargedRawOnLeaves k D d T W →
        LeafChargeMajorizes k R ST SW T W DT DW →
        senderLeafLaw k Z z DT DW := by
  obtain ⟨Z,z,R,run⟩ := measured_native_leaf_charged (k:=k) S ss D d
  refine ⟨Z,z,R,?_⟩
  intro ST SW T W DT DW seed raw fee
  apply senderLeafLaw_of_actual_tanner Z z DT DW
  intro x m stop clean_ pos
  have hx : InScope x := ⟨m,stop,clean_⟩
  obtain ⟨t,ht,prepared⟩ := seed x hx pos
  obtain ⟨each,last⟩ := raw x hx pos
  have charge := fee x hx pos
  obtain ⟨v,hv,done⟩ := run (actualTannerLeaf x pos) (actualTannerBank x pos) rfl
    (actual_tanner_bank_rows x pos) (terminal_bank_m x pos) rfl t (SW x.vars)
    (fun _ _=>T x.vars) (fun _ _=>W x.vars) (T x.vars) (W x.vars) prepared each last
  refine ⟨v,hv.trans ((Nat.add_le_add_right (Nat.add_le_add_right ht 1) _).trans charge.1),?_⟩
  exact space_mono done charge.2

#print axioms sender_law_from_charged_files

def ChargedBasisOnLeaves (k : Nat) (D : Decider) (d : Fin D.k)
    (BT BW : Nat → Nat) : Prop :=
  ∀ (x : Legal (k:=k)), InScope x →
    ∀ p : LeafBypass.Continue (normalized x.leafDecode),
      let a := measuredLaunch k (actualTannerLeaf x p)
      ∃ t ≤ BT x.vars, FileCall.Returns D d (Fields.word a.raw) (Fields.word a.result) t (BW x.vars)

def SeedChargeMajorizes (k A a B b : Nat) (BT BW ST SW : Nat → Nat) : Prop :=
  ∀ (x : Legal (k:=k)), InScope x →
    ∀ p : LeafBypass.Continue (normalized x.leafDecode),
      let leaf := actualTannerLeaf x p
      let P := A*((leafWire leaf).length+((measuredLaunch k leaf).result).length+1)^a
      let Q := B*((measuredSeed k leaf).raw.length+1)^b
      P+BT x.vars+1+Q ≤ ST x.vars ∧ max (P+BW x.vars) Q ≤ SW x.vars

/-- The exact basis output of the charged Tanner search is consumed by the
ordinary seed program, without supplying an extra guessed basis row or
history. Ordinary-seed and ordinary-basis charges refer to one composition. -/
theorem charged_seed_from_basis (k : Nat) (D : Decider) (d : Fin D.k) :
    ∃ S : Decider, ∃ ss : Fin S.k, ∃ A a B b : Nat,
      ∀ BT BW ST SW : Nat → Nat,
        ChargedBasisOnLeaves k D d BT BW → SeedChargeMajorizes k A a B b BT BW ST SW →
        ChargedSeedOnLeaves k S ss ST SW := by
  obtain ⟨S,ss,A,a,B,b,run⟩ := attach_measured_seed k D d
  refine ⟨S,ss,A,a,B,b,?_⟩
  intro BT BW ST SW ready fee x hx p
  obtain ⟨t,ht,in_⟩ := ready x hx p
  obtain ⟨u,hu,out⟩ := run (actualTannerLeaf x p) t (BW x.vars) in_
  have cap := fee x hx p
  refine ⟨u,hu.trans ((Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left ht _) 1) _).trans cap.1),space_mono out cap.2⟩

#print axioms charged_seed_from_basis
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer



set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 NativeDfsControl Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.GeneralSender.ClauseBank
open SharpETH.Compact (lowBits)
open SharpETH.Compact.NativeIncidenceEnvelope (Query)
open SharpETH.Compact.NativeSourceCount (sourceCount)
open SharpETH (generalScale)

def measuredDenseTime (A a : Nat) (C : ℝ) (L : Nat → Nat) (n : Nat) : Nat :=
  Nat.ceil ((A:ℝ)*(L n:ℝ)^a*(2:ℝ)^(C*max 0 (generalScale n)))

def measuredDenseSpace (B b : Nat) (L : Nat → Nat) (n : Nat) : Nat :=
  B*(L n)^b

structure RawSourceEnvelope (ok : SharpETH.Compact.NativeIncidenceEnvelope.Query → Prop) (n L : Nat) (q : SharpETH.Compact.NativeIncidenceEnvelope.Query) : Prop where
  size : q.input.length+1≤L
  vars : q.n=n
  eligible : ok q

theorem charged_single_raw_of_uniform (M : Routine) (ok : SharpETH.Compact.NativeIncidenceEnvelope.Query → Prop)
    (A a B b : Nat) (C : ℝ) (L : Nat → Nat)
    (ready : ∀ q, ok q → ∃ t : Nat,
      (t:ℝ) ≤ (A:ℝ)*((q.input.length+1:Nat):ℝ)^a*(2:ℝ)^(C*max 0 (generalScale q.n)) ∧
      M.takes q.input (lowBits (q.n+1) (sourceCount q)) t (B*(q.input.length+1)^b))
    (q : SharpETH.Compact.NativeIncidenceEnvelope.Query) (n : Nat) (h : RawSourceEnvelope ok n (L n) q) :
    RawParityFileLaw M.device M.out q (measuredDenseTime A a C L n)
      (measuredDenseSpace B b L n) := by
  obtain ⟨t,ht,ret⟩ := ready q h.eligible
  have poly : ((q.input.length+1:Nat):ℝ)^a≤(L n:ℝ)^a := by exact_mod_cast Nat.pow_le_pow_left h.size a
  have room := Nat.mul_le_mul_left B (Nat.pow_le_pow_left h.size b)
  rw [h.vars] at ht
  have c : (t:ℝ)≤(A:ℝ)*(L n:ℝ)^a*(2:ℝ)^(C*max 0 (generalScale n)) :=
    ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left poly (by positivity)) (by positivity))
  change FileCall.Returns M.device M.out _ _ t _ at ret
  exact ⟨t,Nat.cast_le.mp (c.trans (Nat.le_ceil _)),space_mono ret room⟩

/-- The one fixed routine supplied by the verified all-width high/small
selector can supply precisely the leaf schedule's measured t/W slots.
No residual scalar callback is postulated by this transport lemma. -/
theorem charged_raw_leaves_of_uniform (k : Nat) (M : Routine) (ok : SharpETH.Compact.NativeIncidenceEnvelope.Query → Prop)
    (A a B b : Nat) (C : ℝ) (L : Nat → Nat)
    (ready : ∀ q, ok q → ∃ t : Nat,
      (t:ℝ) ≤ (A:ℝ)*((q.input.length+1:Nat):ℝ)^a*(2:ℝ)^(C*max 0 (generalScale q.n)) ∧
      M.takes q.input (lowBits (q.n+1) (sourceCount q)) t (B*(q.input.length+1)^b))
    (legal : ∀ (x : Legal (k:=k)), InScope x →
      ∀ p : LeafBypass.Continue (normalized x.leafDecode),
        let s := chargedLeafPlan x p
        (∀ j : Fin (3*s.table.n), ∀ i : Fin s.limit,
           let a := activeAt s j i
           RawSourceEnvelope ok x.vars (L x.vars) (withBasisScore a.request a.frames)) ∧
        RawSourceEnvelope ok x.vars (L x.vars) (withBasisFinal s.final s.final.selectedRows)) :
    ChargedRawOnLeaves k M.device M.out (measuredDenseTime A a C L) (measuredDenseSpace B b L) := by
  intro x scope pos s
  obtain ⟨each,last⟩ := legal x scope pos
  exact ⟨fun j i=>charged_single_raw_of_uniform M ok A a B b C L ready _ x.vars (each j i),
    charged_single_raw_of_uniform M ok A a B b C L ready _ x.vars last⟩

#print axioms charged_single_raw_of_uniform
#print axioms charged_raw_leaves_of_uniform
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 MainSparse NativeDfsControl Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.GeneralSender.ClauseBank
open SharpETH.HighLaunch
open SharpETH.Compact (lowBits)
open SharpETH.Compact.NativeIncidenceEnvelope (Query)
open SharpETH.Compact.NativeSourceCount (sourceCount)
open SharpETH (generalScale)

def realizedLeafRawSize (k n : Nat) : Nat := (tannerRawQueryPoly k).eval (n+1)

private theorem leaf_query_envelope_of_actual (k : Nat) (x : Legal (k:=k))
    (p : LeafBypass.Continue (normalized x.leafDecode)) (q : SharpETH.Compact.NativeIncidenceEnvelope.Query)
    (h : RealizedLeafRawQuery k q)
    (den : let s := chargedLeafPlan x p
      s.table.clauses.length≤s.table.n*s.B)
    (envelope : let s := chargedLeafPlan x p
      ActualQueryEnvelope q k s.table.n s.rowTermCap) :
    RawSourceEnvelope (RealizedLeafRawQuery k) x.vars (realizedLeafRawSize k x.vars) q := by
  let s := chargedLeafPlan x p
  have cap : q.input.length+1≤2*x.vars+2+(6*x.vars)*
      (2*(2^k*max s.table.clauses.length (ETHSharpOuter.BinaryCodeParams.distanceDenom
        s.table.clauses.length (certifiedB k x.vars)))*(2*x.vars+1)+1) := envelope.bytes
  exact ⟨tanner_query_raw_poly k x.vars s.table.clauses.length _ den cap,envelope.vars,h⟩

theorem actual_raw_scores_eligible (k : Nat) (hk : 0<k) (x : Legal (k:=k))
    (scope : InScope x) (p : LeafBypass.Continue (normalized x.leafDecode)) :
    let s := chargedLeafPlan x p
    (∀ j : Fin (3*s.table.n), ∀ i : Fin s.limit,
      let a := activeAt s j i
      RawSourceEnvelope (RealizedLeafRawQuery k) x.vars (realizedLeafRawSize k x.vars)
        (withBasisScore a.request a.frames)) ∧
    RawSourceEnvelope (RealizedLeafRawQuery k) x.vars (realizedLeafRawSize k x.vars)
      (withBasisFinal s.final s.final.selectedRows) := by
  let s := chargedLeafPlan x p
  have den := actual_plan_measured_density k hk x scope p
  constructor
  · intro j i
    let a := activeAt s j i
    apply leaf_query_envelope_of_actual k x p _ ⟨x,scope,p,Or.inl ⟨j,i,rfl⟩⟩ den
    exact actual_score_envelope s den j i
  · apply leaf_query_envelope_of_actual k x p _ ⟨x,scope,p,Or.inr rfl⟩ den
    exact actual_final_envelope s den

/-- One actual parity routine for all TRUE sparse-leaf requests: small widths
are discharged by the proved small branch, and only reached residual compact
calls at widths ≥20 remain explicit. The callback unit charges are for the
same run and are in the original declared number of variables. -/
theorem charged_raw_leaves_of_reached_residual (k : Nat) (hk : 0<k) (D : Decider) (d : Fin D.k)
    (T W : BareParityInput → Nat) (c : ℝ) (hc : 0≤c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → 20≤x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → W x≤V*(x.file.length+1)^v)
    (kernel : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → 20≤x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t≤T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) (x.scoped.launch.modeQuery (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (sourceCount (x.scoped.launch.modeQuery (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ M : Routine, ∃ A a B b : Nat,
      ChargedRawOnLeaves k M.device M.out
        (measuredDenseTime A a (c+1) (realizedLeafRawSize k))
        (measuredDenseSpace B b (realizedLeafRawSize k)) := by
  obtain ⟨M,A,a,B,b,run⟩ := raw_parity_all_of_sharp_mode_on D d
    (fun x=>RealizedLeafRawQuery k x.q) T W c hc U u V v tcap wcap kernel
  refine ⟨M,A,a,B,b,?_⟩
  apply charged_raw_leaves_of_uniform k M (RealizedLeafRawQuery k) A a B b (c+1) (realizedLeafRawSize k)
  · intro q hq
    exact run ⟨q,realized_raw_positive hq⟩ hq
  · intro x scope p
    exact actual_raw_scores_eligible k hk x scope p

#print axioms actual_raw_scores_eligible
#print axioms charged_raw_leaves_of_reached_residual
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer



set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 MainSparse NativeDfsControl Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ETHSharpOuter.BinaryCodeParams
open ETHSharpOuter.PhysicalGreedy.Rounds
open SharpETH.GeneralSender.ClauseBank
open SharpUpper.Canonical (pair_length)

def seedWidth (k n : Nat) : Nat := (tannerControllerPoly k).eval (n+1)

def seedPrep (k A a n : Nat) : Nat := A*(seedWidth k n+1)^a
def seedEmit (k B b n : Nat) : Nat := B*(2*seedWidth k n+2)^b

def seedTime (k A a B b : Nat) (BT : Nat → Nat) (n : Nat) : Nat :=
    seedPrep k A a n+BT n+1+seedEmit k B b n

def seedSpace (k A a B b : Nat) (BW : Nat → Nat) (n : Nat) : Nat :=
    max (seedPrep k A a n+BW n) (seedEmit k B b n)

private theorem retained_words_fit (s : Frame) :
    s.cnf.length+s.basis.length≤s.encode.length := by
  have plen (u v : Word) : (pair u v).length=2*u.length+1+v.length := pair_length u v
  simp only [Frame.encode,Frame.stable,plen]
  omega

theorem seed_payloads_fit (k : Nat) (hk : 0<k) (x : Legal (k:=k))
    (scope : InScope x) (p : LeafBypass.Continue (normalized x.leafDecode)) :
    let leaf := actualTannerLeaf x p
    (leafWire leaf).length+((measuredLaunch k leaf).result).length≤seedWidth k x.vars := by
  let s := chargedLeafPlan x p
  let l := actualTannerLeaf x p
  let b := actualTannerBank x p
  let u := s.measured 0 0 s.limitPos
  have same : s.source=leafWire l := by
    unfold GreedyPlan.source leafWire
    change SharpUpper.Canonical.source x.vars (b.clauses.map (List.map Subtype.val)) =
      SharpUpper.Canonical.source x.vars l.val.2
    rw [actual_tanner_bank_rows]
  have basis : (measuredLaunch k l).result=(s.cs 0).basis := by
    change (measuredSeed k l).basis=basisPayload u (s.basisFrames u rfl rfl)
    exact measured_seed_basis_match l b rfl (terminal_bank_m x p) rfl
  have d := actual_plan_measured_density k hk x scope p
  have bs : s.B=certifiedB k s.table.n := rfl
  have w : s.table.w=distanceDenom s.table.clauses.length s.B*
      (Nat.log 2 (2*s.table.clauses.length)+1) := by
    change l.addrWidth k=distanceDenom b.clauses.length _*(Nat.log 2 (2*b.clauses.length)+1)
    rw [terminal_bank_m]
    rfl
  have hfit := (actual_controller_byte_bounds s).2.1 0 (Nat.zero_le _)
  have cap : controllerByteBound s≤seedWidth k x.vars := measured_controller_width_poly s bs w d
  change (leafWire l).length+(measuredLaunch k l).result.length≤_
  rw [←same,basis]
  exact (retained_words_fit (s.cs 0)).trans (hfit.trans cap)

theorem seed_assembly_charge_proved (k : Nat) (hk : 0<k) (A a B b : Nat) (BT BW : Nat → Nat) :
    SeedChargeMajorizes k A a B b BT BW (seedTime k A a B b BT) (seedSpace k A a B b BW) := by
  intro x scope p l P Q
  let L := seedWidth k x.vars
  have sum : (leafWire l).length+(measuredLaunch k l).result.length≤L := seed_payloads_fit k hk x scope p
  have raw : (measuredSeed k l).raw.length+1≤2*L+2 := by
    change (pair (leafWire l) (measuredLaunch k l).result).length+1≤_
    have plen (u v : Word) : (pair u v).length=2*u.length+1+v.length := pair_length u v
    rw [plen]
    omega
  have p' : P≤seedPrep k A a x.vars := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right sum 1) _)
  have q' : Q≤seedEmit k B b x.vars := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left raw _)
  exact ⟨Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right p' _) 1) q',
    max_le_max (Nat.add_le_add_right p' _) q'⟩

/-- Turn actual exact basis receipts into the exact initialized sender
routine. The former seed-format overhead assumption is discharged. -/
theorem measured_seed_from_charged_basis (k : Nat) (hk : 0<k) (D : Decider) (d : Fin D.k)
    (BT BW : Nat → Nat) (ready : ChargedBasisOnLeaves k D d BT BW) :
    ∃ S : Decider, ∃ s : Fin S.k, ∃ A a B b : Nat,
      ChargedSeedOnLeaves k S s (seedTime k A a B b BT) (seedSpace k A a B b BW) := by
  obtain ⟨S,s,A,a,B,b,run⟩ := charged_seed_from_basis k D d
  exact ⟨S,s,A,a,B,b,run BT BW _ _ ready (seed_assembly_charge_proved k hk A a B b BT BW)⟩

#print axioms seed_payloads_fit
#print axioms seed_assembly_charge_proved
#print axioms measured_seed_from_charged_basis

open SharpETH (generalScale)
open CanonicalIngress (generalScale_nonneg)

def seedPrepPoly (k A a : Nat) : ResourcePoly :=
  .times (.constant A)
    (.power (.plus (tannerControllerPoly k) (.constant 1)) a)

def seedEmitPoly (k B b : Nat) : ResourcePoly :=
  .times (.constant B)
    (.power (.plus (.times (.constant 2) (tannerControllerPoly k)) (.constant 2)) b)

def seedExtraPoly (k A a B b : Nat) : ResourcePoly :=
  .plus (.plus (seedPrepPoly k A a) (.constant 1)) (seedEmitPoly k B b)

/-- The seed's exact file allocation and copy costs are absorbed without
increasing the basis routine's sharp exponent. -/
theorem seed_rates_from_basis_rates (k A a B b : Nat) (BT BW : Nat → Nat)
    (C : ℝ) (hC : 0≤C) (P p Q q : Nat)
    (time : ∀ n : Nat, 20≤n → (BT n:ℝ)≤(P:ℝ)*((n:ℝ)+1)^p*(2:ℝ)^(C*generalScale n))
    (space : ∀ n : Nat, 20≤n → BW n≤Q*(n+1)^q) :
    ∃ A' a' B' b' : Nat,
      (∀ n : Nat, 20≤n → (seedTime k A a B b BT n:ℝ)≤
        (A':ℝ)*((n:ℝ)+1)^a'*(2:ℝ)^(C*generalScale n)) ∧
      (∀ n : Nat, 20≤n → seedSpace k A a B b BW n≤B'*(n+1)^b') := by
  obtain ⟨Z,z,h⟩ := (seedExtraPoly k A a B b).polynomial
  let X := max p z
  let Y := max q z
  refine ⟨P+Z,X,Q+Z,Y,?_,?_⟩
  · intro n hn
    let N := n+1
    let F := (2:ℝ)^(C*generalScale n)
    have hN : 1≤N := Nat.succ_le_succ (Nat.zero_le _)
    have nr : (1:ℝ)≤(N:ℝ) := by exact_mod_cast hN
    have e : (1:ℝ)≤F := Real.one_le_rpow (by norm_num) (mul_nonneg hC (generalScale_nonneg hn))
    have a0 : ((seedExtraPoly k A a B b).eval N:ℝ)≤(Z:ℝ)*(N:ℝ)^X := by
      exact_mod_cast (h N hN).trans (Nat.mul_le_mul_left Z
        (Nat.pow_le_pow_right hN (le_max_right p z)))
    have s : (BT n:ℝ)≤(P:ℝ)*(N:ℝ)^X*F := by
      have old : (BT n:ℝ)≤(P:ℝ)*(N:ℝ)^p*F := by
        simpa only [N,F,Nat.cast_add,Nat.cast_one] using time n hn
      exact old.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ nr (le_max_left p z)) (by positivity))
        (by positivity))
    have overhead := a0.trans (le_mul_of_one_le_right (by positivity) e)
    have sum := add_le_add overhead s
    rw [←show (N:ℝ)=(n:ℝ)+1 from by simp [N]]
    change ((seedPrep k A a n+BT n+1+seedEmit k B b n:Nat):ℝ)≤(↑(P+Z):ℝ)*(N:ℝ)^X*F
    change ((seedPrep k A a n+1+seedEmit k B b n:Nat):ℝ)+(BT n:ℝ)≤_ at sum
    push_cast at sum ⊢
    calc
      _ = ((seedPrep k A a n:ℝ)+1+(seedEmit k B b n:ℝ))+(BT n:ℝ) := by ring
      _ ≤ _ := by apply sum.trans; apply le_of_eq; ring
  · intro n hn
    let N := n+1
    have hN : 1≤N := Nat.succ_le_succ (Nat.zero_le _)
    have alloc : (seedExtraPoly k A a B b).eval N≤Z*N^Y :=
      (h N hN).trans (Nat.mul_le_mul_left Z (Nat.pow_le_pow_right hN (le_max_right q z)))
    have s : BW n≤Q*N^Y := (space n hn).trans (Nat.mul_le_mul_left Q
      (Nat.pow_le_pow_right hN (le_max_left q z)))
    have qq := Nat.add_le_add s alloc
    change BW n+(seedPrep k A a n+1+seedEmit k B b n)≤_ at qq
    unfold seedSpace
    change max (seedPrep k A a n+BW n) (seedEmit k B b n)≤(Q+Z)*N^Y
    rw [Nat.add_mul]
    apply max_le <;> omega

#print axioms seed_rates_from_basis_rates
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer


set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.GeneralSender.ClauseBank

structure BasisTannerTariff where
  graph : ActualTannerSearchBudget
  local_ : ActualTannerSearchBudget
  A : Nat
  a : Nat
  B : Nat
  b : Nat
  C : Nat
  c : Nat
  V : Nat
  v : Nat

def BasisTannerTariff.clock {k : Nat} (F : BasisTannerTariff) (s : BasisLauncher k) : Nat :=
  let h := canonicalWitness k s.leaf
  let P := F.A*((leafWire s.leaf).length+h.graphBytes.length+1)^F.a
  let Q := F.B*(h.leafGraph.length+h.localBytes.length+1)^F.b
  let R := F.C*(s.raw.length+h.raw.length+1)^F.c
  let S := F.V*(s.prep.raw.length+1)^F.v
  R+(P+F.graph.graphTime k s.leaf+1+(Q+F.local_.localTime k s.leaf))+1+S

def BasisTannerTariff.room {k : Nat} (F : BasisTannerTariff) (s : BasisLauncher k) : Nat :=
  let h := canonicalWitness k s.leaf
  let P := F.A*((leafWire s.leaf).length+h.graphBytes.length+1)^F.a
  let Q := F.B*(h.leafGraph.length+h.localBytes.length+1)^F.b
  let R := F.C*(s.raw.length+h.raw.length+1)^F.c
  let S := F.V*(s.prep.raw.length+1)^F.v
  max (R+max (P+F.graph.graphSpace k s.leaf) (Q+F.local_.localSpace k s.leaf)) S

def BasisTariffOnLeaves (k : Nat) (F : BasisTannerTariff)
    (BT BW : Nat → Nat) : Prop :=
  ∀ (x : Legal (k:=k)), InScope x →
    ∀ p : LeafBypass.Continue (normalized x.leafDecode),
      let t := measuredLaunch k (actualTannerLeaf x p)
      F.clock t≤BT x.vars ∧ F.room t≤BW x.vars

/-- The initializer's compute premises fully discharged using actual
ordinary graph/local search and shortened-digit row emission. Only a
numeric upper envelope for its literal known charge remains to be chosen. -/
theorem true_seed_from_fixed_basis (k : Nat) (hk : 0<k) :
    ∃ S : Decider, ∃ s : Fin S.k, ∃ F : BasisTannerTariff, ∃ A a B b : Nat,
      ∀ BT BW : Nat → Nat, BasisTariffOnLeaves k F BT BW →
        ChargedSeedOnLeaves k S s (seedTime k A a B b BT) (seedSpace k A a B b BW) := by
  obtain ⟨D,d,G,L,A,a,B,b,C,c,V,v,basis⟩ := actual_measured_charged_basis k
  let F : BasisTannerTariff := ⟨G,L,A,a,B,b,C,c,V,v⟩
  obtain ⟨S,s,H,h,J,j,seed⟩ := charged_seed_from_basis k D d
  refine ⟨S,s,F,H,h,J,j,?_⟩
  intro BT BW fee
  apply seed BT BW _ _ _ (seed_assembly_charge_proved k hk H h J j BT BW)
  intro x scope p
  obtain ⟨t,ht,out⟩ := basis (measuredLaunch k (actualTannerLeaf x p))
  have cap := fee x scope p
  exact ⟨t,ht.trans cap.1,space_mono out cap.2⟩

#print axioms true_seed_from_fixed_basis
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer


set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.BinaryCodeParams

def leafControllerSize (k n : Nat) : Nat :=
  (tannerControllerPoly k).eval (n+1)

def leafTrials (k n : Nat) : Nat :=
  2^(senderTrialCoeff k*(senderLog n)^(4*(k-1)+3))

def leafSenderClock (k : Nat) (R : GreedyTariff) (ST T : Nat → Nat) (n : Nat) : Nat :=
  let L := leafControllerSize k n
  ST n+1+30000*(n+1)*(L+R.overhead L+1)*(leafTrials k n+1)*(T n+1)

def leafSenderSpace (k : Nat) (R : GreedyTariff) (SW W : Nat → Nat) (n : Nat) : Nat :=
  let L := leafControllerSize k n
  max (SW n) (2048*(L+R.overhead L+W n+1))

/-- Removing the guessed numerical aggregate bound: true frame bytes,
exact trial cardinality and literal controller costs determine this cap.
Only the independently accounted seed and parity budgets remain inputs. -/
theorem majorizes_actual_leaf (k : Nat) (hk : 0<k) (R : GreedyTariff)
    (ST SW T W : Nat → Nat) :
    LeafChargeMajorizes k R ST SW T W (leafSenderClock k R ST T) (leafSenderSpace k R SW W) := by
  intro x scope p s
  let n := x.vars
  let L := leafControllerSize k n
  have den := actual_plan_measured_density k hk x scope p
  have b : s.B=certifiedB k s.table.n := rfl
  have w : s.table.w=distanceDenom s.table.clauses.length s.B*
      (Nat.log 2 (2*s.table.clauses.length)+1) := by
    change (actualTannerLeaf x p).addrWidth k =
      distanceDenom (actualTannerBank x p).clauses.length _*
        (Nat.log 2 (2*(actualTannerBank x p).clauses.length)+1)
    rw [terminal_bank_m]
    rfl
  have hL : controllerByteBound s≤L := measured_controller_width_poly s b w den
  obtain ⟨hn,frame,bank⟩ := actual_controller_byte_bounds s
  have cfg : GreedyControllerUniform R s L (R.overhead L) :=
    checked_greedy_serial_overhead R s L (hn.trans hL)
      (fun j hj=>(frame j hj).trans hL) (fun j hj i _=>(bank j hj i).trans hL)
  obtain ⟨ht,hs⟩ := checked_greedy_uniform_cost R s L (R.overhead L) (T n) (W n) cfg
  have lb : s.limit≤leafTrials k n :=
    actual_sender_trial_upper k n s.table.clauses.length den
  have headN : s.table.n=n := rfl
  constructor
  · have bound := (ht.trans (aggregate_time_product_bound s.table.n s.limit L (R.overhead L) (T n)))
    rw [headN] at bound
    have shift := Nat.mul_le_mul_right (T n+1)
      (Nat.mul_le_mul_left (30000*(n+1)*(L+R.overhead L+1)) (Nat.add_le_add_right lb 1))
    exact Nat.add_le_add_left (bound.trans shift) _
  · exact max_le_max le_rfl (hs.trans (aggregate_space_linear_bound L (R.overhead L) (W n)))

#print axioms majorizes_actual_leaf

open Paper7 NativeDfsControl Files NativeDfsControl.Routines CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.HighLaunch
open SharpETH.Compact (lowBits)
open SharpETH.Compact.NativeSourceCount (sourceCount)
open SharpETH (generalScale)

/-- Real (n<20) parity fallback; at larger sizes only true reached mode
calls need an implementation. The seed is the independently charged
ordinary Tanner-basis+initializer, not an assumed whole-leaf solver. -/
theorem sender_law_with_reached_parity (k : Nat) (hk : 0<k)
    (S : Decider) (ss : Fin S.k) (ST SW : Nat → Nat)
    (seed : ChargedSeedOnLeaves k S ss ST SW)
    (D : Decider) (d : Fin D.k)
    (T W : BareParityInput → Nat) (c : ℝ) (hc : 0≤c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → 20≤x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → W x≤V*(x.file.length+1)^v)
    (kernel : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → 20≤x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t≤T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) (x.scoped.launch.modeQuery (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (sourceCount (x.scoped.launch.modeQuery (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ R : GreedyTariff, ∃ A a B b : Nat,
      senderLeafLaw k Z z
        (leafSenderClock k R ST (measuredDenseTime A a (c+1) (realizedLeafRawSize k)))
        (leafSenderSpace k R SW (measuredDenseSpace B b (realizedLeafRawSize k))) := by
  obtain ⟨M,A,a,B,b,raw⟩ := charged_raw_leaves_of_reached_residual k hk D d T W c hc U u V v tcap wcap kernel
  let t := measuredDenseTime A a (c+1) (realizedLeafRawSize k)
  let q := measuredDenseSpace B b (realizedLeafRawSize k)
  obtain ⟨Z,z,R,attach⟩ := sender_law_from_charged_files k S ss M.device M.out
  exact ⟨Z,z,R,A,a,B,b,attach ST SW t q _ _ seed raw (majorizes_actual_leaf k hk R ST SW t q)⟩

#print axioms sender_law_with_reached_parity
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer


set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open SharpETH.GeneralSender.ClauseBank
open SharpETH (generalScale)
open CanonicalIngress (generalScale_nonneg)

def leafOverheadPoly (k : Nat) (R : GreedyTariff) : ResourcePoly :=
  .times (.constant R.maxCoefficient)
    (.power (.plus (.times (.constant 2) (tannerControllerPoly k)) (.constant 3)) R.maxExponent)

def leafClockFactorPoly (k : Nat) (R : GreedyTariff) : ResourcePoly :=
  .times (.times (.constant 30000) .len)
    (.plus (.plus (tannerControllerPoly k) (leafOverheadPoly k R)) (.constant 1))

def leafDensePoly (k A a : Nat) : ResourcePoly :=
  .times (.constant A) (.power (tannerRawQueryPoly k) a)

private theorem natTime_add_one_le (P : Nat) (C g : ℝ) (hC : 0≤C) (hg : 0≤g) :
    ((Nat.ceil ((P:ℝ)*(2:ℝ)^(C*g))+1:Nat):ℝ) ≤
      ((P+2:Nat):ℝ)*(2:ℝ)^(C*g) := by
  have h : (1:ℝ)≤(2:ℝ)^(C*g) := Real.one_le_rpow (by norm_num) (mul_nonneg hC hg)
  let E := (2:ℝ)^(C*g)
  have eps := (Nat.ceil_lt_add_one (show 0≤(P:ℝ)*E by positivity)).le
  push_cast
  calc
    _ ≤ (P:ℝ)*E+1+1 := add_le_add_right eps 1
    _ ≤ (P:ℝ)*E+2*E := by linarith
    _ = _ := by ring

theorem charged_sender_caps_sharp (k : Nat) (R : GreedyTariff) (ST SW : Nat → Nat)
    (A a B b As ps Bs qs : Nat) (C Cs : ℝ) (hC : 0≤C) (hCs : 0≤Cs)
    (seedT : ∀ n : Nat, 20≤n →
      (ST n:ℝ)≤(As:ℝ)*((n:ℝ)+1)^ps*(2:ℝ)^(Cs*generalScale n))
    (seedW : ∀ n : Nat, 20≤n → SW n≤Bs*(n+1)^qs) :
    ∃ F f G g : Nat, ∃ E : ℝ, 0≤E ∧
      (∀ n : Nat, 20≤n →
        (leafSenderClock k R ST (measuredDenseTime A a C (realizedLeafRawSize k)) n:ℝ)≤
          (F:ℝ)*((n:ℝ)+1)^f*(2:ℝ)^(E*generalScale n)) ∧
      (∀ n : Nat, 20≤n →
        leafSenderSpace k R SW (measuredDenseSpace B b (realizedLeafRawSize k)) n ≤ G*(n+1)^g) := by
  let P := leafClockFactorPoly k R
  let Pe := ResourcePoly.plus (leafDensePoly k A a) (.constant 2)
  let Pw := ResourcePoly.times (.constant 2048)
    (.plus (.plus (.plus (tannerControllerPoly k) (leafOverheadPoly k R))
      (leafDensePoly k B b)) (.constant 1))
  obtain ⟨Lp,lp,hP⟩ := P.polynomial
  obtain ⟨Le,le,hE⟩ := Pe.polynomial
  obtain ⟨Lw,lw,hW⟩ := Pw.polynomial
  obtain ⟨Cr,hr,trial⟩ := literal_trial_scale (senderTrialCoeff k) (4*(k-1)+3)
  let f := max ps (lp+le)
  let q := max qs lw
  let E := max Cs (Cr+C)
  have E0 : 0≤E := hCs.trans (le_max_left _ _)
  refine ⟨As+1+2*Lp*Le,f,Bs+Lw,q,E,E0,?_,?_⟩
  · intro n hn
    let N := n+1
    let v := generalScale n
    have n0 : 1≤N := Nat.succ_le_succ (Nat.zero_le _)
    have nr : (1:ℝ)≤(N:ℝ) := by exact_mod_cast n0
    have v0 : 0≤v := generalScale_nonneg hn
    have p0 : (P.eval N:ℝ)≤(Lp:ℝ)*(N:ℝ)^lp := by exact_mod_cast hP N n0
    have q0 : (Pe.eval N:ℝ)≤(Le:ℝ)*(N:ℝ)^le := by exact_mod_cast hE N n0
    have ρ : (leafTrials k n:ℝ)≤(2:ℝ)^(Cr*v) := trial n _ hn le_rfl
    have un : (1:ℝ)≤(2:ℝ)^(Cr*v) := Real.one_le_rpow (by norm_num) (mul_nonneg hr v0)
    have trials :
        ((leafTrials k n+1:Nat):ℝ)≤2*(2:ℝ)^(Cr*v) := by
      push_cast
      linarith
    have readyT :
        ((measuredDenseTime A a C (realizedLeafRawSize k) n+1:Nat):ℝ)≤
          (Le:ℝ)*(N:ℝ)^le*(2:ℝ)^(C*v) := by
      have d := natTime_add_one_le ((leafDensePoly k A a).eval N) C v hC v0
      have eq : ((leafDensePoly k A a).eval N:ℝ)=
          (A:ℝ)*(realizedLeafRawSize k n:ℝ)^a := by
        unfold leafDensePoly realizedLeafRawSize
        simp [ResourcePoly.eval,N]
      have same : ((2:ℝ)^(C*max 0 v))=(2:ℝ)^(C*v) := by rw [max_eq_right v0]
      unfold measuredDenseTime
      change ((Nat.ceil ((A:ℝ)*(realizedLeafRawSize k n:ℝ)^a*
        (2:ℝ)^(C*max 0 v))+1:Nat):ℝ) ≤ _
      rw [same,←eq]
      exact d.trans (mul_le_mul_of_nonneg_right q0 (by positivity))
    have work0 := mul_le_mul (mul_le_mul p0 trials (by positivity) (by positivity))
      readyT (by positivity) (by positivity)
    have work :
      (P.eval N:ℝ)*((leafTrials k n+1:Nat):ℝ)*
        ((measuredDenseTime A a C (realizedLeafRawSize k) n+1:Nat):ℝ) ≤
      ((2*Lp*Le:Nat):ℝ)*(N:ℝ)^(lp+le)*(2:ℝ)^((Cr+C)*v) := by
      apply work0.trans
      apply le_of_eq
      have eq : (2:ℝ)^(Cr*v)*(2:ℝ)^(C*v)=(2:ℝ)^((Cr+C)*v) := by
        rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      rw [pow_add,←eq]
      push_cast
      ring
    have ex (d : ℝ) (h : d≤E) : (2:ℝ)^(d*v)≤(2:ℝ)^(E*v) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right h v0)
    have na (i : Nat) (h : i≤f) : (N:ℝ)^i≤(N:ℝ)^f := pow_le_pow_right₀ nr h
    have s : (ST n:ℝ)≤(As:ℝ)*(N:ℝ)^f*(2:ℝ)^(E*v) := by
      have a := mul_le_mul (mul_le_mul_of_nonneg_left (na ps (le_max_left _ _)) (by positivity : 0≤(As:ℝ)))
        (ex Cs (le_max_left _ _)) (by positivity) (by positivity)
      have prior : (ST n:ℝ) ≤ (As:ℝ)*(N:ℝ)^ps*(2:ℝ)^(Cs*v) := by
        simpa only [N,Nat.cast_add,Nat.cast_one,v] using seedT n hn
      exact prior.trans a
    have w : (P.eval N:ℝ)*((leafTrials k n+1:Nat):ℝ)*
        ((measuredDenseTime A a C (realizedLeafRawSize k) n+1:Nat):ℝ) ≤
      ((2*Lp*Le:Nat):ℝ)*(N:ℝ)^f*(2:ℝ)^(E*v) :=
      work.trans (mul_le_mul (mul_le_mul_of_nonneg_left (na (lp+le) (le_max_right _ _)) (by positivity))
        (ex _ (le_max_right _ _)) (by positivity) (by positivity))
    have one : (1:ℝ)≤(N:ℝ)^f*(2:ℝ)^(E*v) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ nr) (Real.one_le_rpow (by norm_num) (mul_nonneg E0 v0))
    have full := add_le_add (add_le_add s one) w
    change ((ST n+1+P.eval N*(leafTrials k n+1)*
      (measuredDenseTime A a C (realizedLeafRawSize k) n+1):Nat):ℝ) ≤ _
    push_cast at full ⊢
    rw [←show ((N:Nat):ℝ)=(n:ℝ)+1 from by simp [N]]
    refine full.trans ?_
    apply le_of_eq
    ring
  · intro n hn
    have n0 : 1≤n+1 := Nat.succ_le_succ (Nat.zero_le _)
    have s := (seedW n hn).trans
      (Nat.mul_le_mul_left Bs (Nat.pow_le_pow_right n0 (le_max_left qs lw)))
    have w := (hW (n+1) n0).trans
      (Nat.mul_le_mul_left Lw (Nat.pow_le_pow_right n0 (le_max_right qs lw)))
    change max (SW n) (Pw.eval (n+1)) ≤ _
    rw [Nat.add_mul]
    exact max_le (s.trans (Nat.le_add_right _ _)) (w.trans (Nat.le_add_left _ _))

#print axioms charged_sender_caps_sharp
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer


set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
namespace SharpETH.Ordinary
open Paper7 NativeDfsControl Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.Fixed.CanonicalDispatch SharpETH.Fixed.CodeNormalization
open ETHSharpOuter.SparseDfs.Flower
open LeafRenderer
open SharpETH.HighLaunch
open SharpETH.Compact (lowBits)
open SharpETH.Compact.NativeSourceCount (sourceCount)

def SharpCountsBoth (k : Nat) (Z : Routine) : Prop :=
      (∃ A p B q : Nat, ∃ R E : ℝ, 0≤R ∧ 0≤E ∧
        ∀ i : SharpETH.Fixed.CanonicalDispatch.Input, physicallyCanonical i.rows → widthOK k i →
          ∃ t : Nat, (t:ℝ)≤(A:ℝ)*(size i:ℝ)^p*(2:ℝ)^(E+R*max 0 (generalScale i.n)) ∧
          Z.takes (src i) (out i) t (B*(size i)^q)) ∧
      (∀ δ : Nat, ∃ A p B q K : Nat,
        ∀ i : SharpETH.Fixed.CanonicalDispatch.Input, physicallyCanonical i.rows → widthOK k i → i.rows.length≤δ*i.n →
          ∃ t : Nat, (t:ℝ)≤(A:ℝ)*(size i:ℝ)^p*(2:ℝ)^(exponent k K i (δ:ℝ)) ∧
          Z.takes (src i) (out i) t (B*(size i)^q))

/-- Both sharp rates for one ordinary canonical-file routine,
without a generic live-terminal solver premise. The actual ordinary
initializer and the reached ≥20 residual scalar count calls are
still explicit; no residual call at width <20 is assumed. -/
theorem t2_both_from_reached_mode (k : Nat) (hk : 2≤k)
    (S : Decider) (ss : Fin S.k) (ST SW : Nat → Nat)
    (seed : ChargedSeedOnLeaves k S ss ST SW)
    (As ps Bs qs : Nat) (Cs : ℝ) (hCs : 0≤Cs)
    (seedT : ∀ n : Nat, 20≤n →
      (ST n:ℝ)≤(As:ℝ)*((n:ℝ)+1)^ps*(2:ℝ)^(Cs*generalScale n))
    (seedW : ∀ n : Nat, 20≤n → SW n≤Bs*(n+1)^qs)
    (D : Decider) (d : Fin D.k)
    (T W : BareParityInput → Nat) (c : ℝ) (hc : 0≤c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → 20≤x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → W x≤V*(x.file.length+1)^v)
    (kernel : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → 20≤x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t≤T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) (x.scoped.launch.modeQuery (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (sourceCount (x.scoped.launch.modeQuery (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ Z : Routine, SharpCountsBoth k Z := by
  have k0 : 0<k := by omega
  obtain ⟨Z,z,R,A,a,B,b,leaf⟩ := sender_law_with_reached_parity k k0 S ss ST SW seed
    D d T W c hc U u V v tcap wcap kernel
  obtain ⟨F,f,G,g,E,hE,clock,space⟩ := charged_sender_caps_sharp k R ST SW
    A a B b As ps Bs qs (c+1) Cs (by linarith) hCs seedT seedW
  exact t2_both_size_all_of_live k hk Z z _ _ leaf E hE F f G g clock space

#print axioms t2_both_from_reached_mode

/-- Entire canonical-input algorithm, conditional only on reached
residual compact execution at large widths and numerical rate bounds for
the already constructed, exactly charged Tanner basis implementation. -/
theorem t2_both_from_fixed_basis_and_reached_mode (k : Nat) (hk : 2≤k)
    (D : Decider) (d : Fin D.k)
    (T W : BareParityInput → Nat) (c : ℝ) (hc : 0≤c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → 20≤x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → W x≤V*(x.file.length+1)^v)
    (kernel : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → 20≤x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t≤T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) (x.scoped.launch.modeQuery (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (sourceCount (x.scoped.launch.modeQuery (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ F : BasisTannerTariff,
      ∀ (BT BW : Nat → Nat) (a u b v : Nat) (e : ℝ), 0≤e →
        BasisTariffOnLeaves k F BT BW →
        (∀ n : Nat, 20≤n → (BT n:ℝ)≤(a:ℝ)*((n:ℝ)+1)^u*(2:ℝ)^(e*generalScale n)) →
        (∀ n : Nat, 20≤n → BW n≤b*(n+1)^v) →
        ∃ Z : Routine, SharpCountsBoth k Z := by
  obtain ⟨S,s,F,A,a,B,b,ready⟩ := true_seed_from_fixed_basis k (by omega)
  refine ⟨F,?_⟩
  intro BT BW a0 u0 b0 v0 e he input atime aspace
  obtain ⟨P,p,Q,q,time,space⟩ := seed_rates_from_basis_rates k A a B b BT BW
    e he a0 u0 b0 v0 atime aspace
  exact t2_both_from_reached_mode k hk S s _ _ (ready BT BW input)
    P p Q q e he time space D d T W c hc U u V v tcap wcap kernel

#print axioms t2_both_from_fixed_basis_and_reached_mode
end SharpETH.Ordinary


set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open Paper7 MainSparse NativeDfsControl Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.GeneralSender.ClauseBank
open SharpETH.HighLaunch
open SharpETH.Compact (lowBits)
open SharpETH.Compact.NativeIncidenceEnvelope (Query)
open SharpETH.Compact.NativeSourceCount (sourceCount)
open SharpETH (generalScale)


theorem charged_raw_leaves_at_cutoff (k : Nat) (hk : 0<k) (N : Nat) (minN : 20≤N) (D : Decider) (d : Fin D.k)
    (T W : BareParityInput → Nat) (c : ℝ) (hc : 0≤c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → N≤x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → W x≤V*(x.file.length+1)^v)
    (kernel : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → N≤x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t≤T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) (x.scoped.launch.modeQuery (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (sourceCount (x.scoped.launch.modeQuery (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ M : Routine, ∃ A a B b : Nat,
      ChargedRawOnLeaves k M.device M.out
        (measuredDenseTime A a (c+1) (realizedLeafRawSize k))
        (measuredDenseSpace B b (realizedLeafRawSize k)) := by
  obtain ⟨M,A,a,B,b,run⟩ := raw_parity_sharp_at_cutoff_on N minN D d
    (fun x=>RealizedLeafRawQuery k x.q) T W c hc U u V v tcap wcap kernel
  refine ⟨M,A,a,B,b,?_⟩
  apply charged_raw_leaves_of_uniform k M (RealizedLeafRawQuery k) A a B b (c+1) (realizedLeafRawSize k)
  · intro q hq
    exact run ⟨q,realized_raw_positive hq⟩ hq
  · intro x scope p
    exact actual_raw_scores_eligible k hk x scope p


#print axioms charged_raw_leaves_at_cutoff

theorem sender_law_at_cutoff (k : Nat) (hk : 0<k) (N : Nat) (minN : 20≤N)
    (S : Decider) (ss : Fin S.k) (ST SW : Nat → Nat)
    (seed : ChargedSeedOnLeaves k S ss ST SW)
    (D : Decider) (d : Fin D.k)
    (T W : BareParityInput → Nat) (c : ℝ) (hc : 0≤c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → N≤x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → W x≤V*(x.file.length+1)^v)
    (kernel : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → N≤x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t≤T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) (x.scoped.launch.modeQuery (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (sourceCount (x.scoped.launch.modeQuery (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ R : GreedyTariff, ∃ A a B b : Nat,
      senderLeafLaw k Z z
        (leafSenderClock k R ST (measuredDenseTime A a (c+1) (realizedLeafRawSize k)))
        (leafSenderSpace k R SW (measuredDenseSpace B b (realizedLeafRawSize k))) := by
  obtain ⟨M,A,a,B,b,raw⟩ := charged_raw_leaves_at_cutoff k hk N minN D d T W c hc U u V v tcap wcap kernel
  let t := measuredDenseTime A a (c+1) (realizedLeafRawSize k)
  let q := measuredDenseSpace B b (realizedLeafRawSize k)
  obtain ⟨Z,z,R,attach⟩ := sender_law_from_charged_files k S ss M.device M.out
  exact ⟨Z,z,R,A,a,B,b,attach ST SW t q _ _ seed raw (majorizes_actual_leaf k hk R ST SW t q)⟩

#print axioms sender_law_at_cutoff

end ETHSharpOuter.SparseDfs.Flower.LeafRenderer

namespace SharpETH.Ordinary
open Paper7 NativeDfsControl Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.Fixed.CanonicalDispatch SharpETH.Fixed.CodeNormalization
open ETHSharpOuter.SparseDfs.Flower
open LeafRenderer
open SharpETH.HighLaunch
open SharpETH.Compact (lowBits)
open SharpETH.Compact.NativeSourceCount (sourceCount)

theorem t2_both_at_cutoff (k : Nat) (hk : 2≤k) (N : Nat) (minN : 20≤N)
    (S : Decider) (ss : Fin S.k) (ST SW : Nat → Nat)
    (seed : ChargedSeedOnLeaves k S ss ST SW)
    (As ps Bs qs : Nat) (Cs : ℝ) (hCs : 0≤Cs)
    (seedT : ∀ n : Nat, 20≤n →
      (ST n:ℝ)≤(As:ℝ)*((n:ℝ)+1)^ps*(2:ℝ)^(Cs*generalScale n))
    (seedW : ∀ n : Nat, 20≤n → SW n≤Bs*(n+1)^qs)
    (D : Decider) (d : Fin D.k)
    (T W : BareParityInput → Nat) (c : ℝ) (hc : 0≤c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → N≤x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → W x≤V*(x.file.length+1)^v)
    (kernel : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → N≤x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t≤T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) (x.scoped.launch.modeQuery (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (sourceCount (x.scoped.launch.modeQuery (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ Z : Routine, SharpCountsBoth k Z := by
  have k0 : 0<k := by omega
  obtain ⟨Z,z,R,A,a,B,b,leaf⟩ := sender_law_at_cutoff k k0 N minN S ss ST SW seed
    D d T W c hc U u V v tcap wcap kernel
  obtain ⟨F,f,G,g,E,hE,clock,space⟩ := charged_sender_caps_sharp k R ST SW
    A a B b As ps Bs qs (c+1) Cs (by linarith) hCs seedT seedW
  exact t2_both_size_all_of_live k hk Z z _ _ leaf E hE F f G g clock space

#print axioms t2_both_at_cutoff

/-- Entire canonical-input algorithm, conditional only on reached
residual compact execution at large widths and numerical rate bounds for
the already constructed, exactly charged Tanner basis implementation. -/
theorem t2_both_from_fixed_basis_at_cutoff (k : Nat) (hk : 2≤k) (N : Nat) (minN : 20≤N)
    (D : Decider) (d : Fin D.k)
    (T W : BareParityInput → Nat) (c : ℝ) (hc : 0≤c) (U u V v : Nat)
    (tcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → N≤x.q.n →
      (T x:ℝ) ≤ (U:ℝ)*((x.file.length+1:Nat):ℝ)^u*(2:ℝ)^(c*generalScale x.q.n))
    (wcap : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → W x≤V*(x.file.length+1)^v)
    (kernel : ∀ x : BareParityInput, RealizedLeafRawQuery k x.q → N≤x.q.n →
      ∀ i : Fin (2^Width x.scoped.launch), ∃ t≤T x,
        FileCall.Returns D d
          (Fields.word (pair (tally x.q.n) (x.scoped.launch.modeQuery (branchAt x.scoped.launch i)).input))
          (Fields.word (lowBits (x.q.n+1)
            (sourceCount (x.scoped.launch.modeQuery (branchAt x.scoped.launch i))))) t (W x)) :
    ∃ F : BasisTannerTariff,
      ∀ (BT BW : Nat → Nat) (a u b v : Nat) (e : ℝ), 0≤e →
        BasisTariffOnLeaves k F BT BW →
        (∀ n : Nat, 20≤n → (BT n:ℝ)≤(a:ℝ)*((n:ℝ)+1)^u*(2:ℝ)^(e*generalScale n)) →
        (∀ n : Nat, 20≤n → BW n≤b*(n+1)^v) →
        ∃ Z : Routine, SharpCountsBoth k Z := by
  obtain ⟨S,s,F,A,a,B,b,ready⟩ := true_seed_from_fixed_basis k (by omega)
  refine ⟨F,?_⟩
  intro BT BW a0 u0 b0 v0 e he input atime aspace
  obtain ⟨P,p,Q,q,time,space⟩ := seed_rates_from_basis_rates k A a B b BT BW
    e he a0 u0 b0 v0 atime aspace
  exact t2_both_at_cutoff k hk N minN S s _ _ (ready BT BW input)
    P p Q q e he time space D d T W c hc U u V v tcap wcap kernel

#print axioms t2_both_from_fixed_basis_at_cutoff
end SharpETH.Ordinary