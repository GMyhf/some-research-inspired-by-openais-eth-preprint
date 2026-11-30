import Paper7.QuadraticVerifierPhysicalGateHeaders

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure OutputMachine where
  device : Decider
  out : Fin device.k
def OutputMachine.Has (P : OutputMachine) (x y : Input) (t : ℕ):Prop:=Decoder.At P.device P.out x y t
def OutputMachine.thenRun (P Q : OutputMachine):OutputMachine:=⟨Preparation.call P.device P.out Q.device,Preparation.slot P.out Q.out⟩
theorem then_run (P Q : OutputMachine) (x y z : Input) (p q : ℕ) (hp:P.Has x y p) (hq:Q.Has y z q):
    (P.thenRun Q).Has x z (p+1+q):=Decoder.thenAt hp hq
def normalizer:OutputMachine:=⟨CountCompiler.Listings.machine,CountCompiler.Listings.out⟩
def familyRig (F : Family 1) (s : FamilyFile.Selection 1):OutputMachine:=⟨FamilyFile.transducer F s,FamilyFile.output F s⟩
def InputBounded (M : OutputMachine):Prop:=∃K e : ℕ,∀{w g : ℕ}(s : Source w g),
  M.Has (Fields.word s.spelling) (Fields.word s.records) (K*(s.budget+1)^e)
theorem family_raw (F : Family 1) (sel : FamilyFile.Selection 1)
    (correct:∀{w g : ℕ}(s : Source w g),FamilyFile.original F sel (Fields.word (listedFile s))=s.records):
    InputBounded (normalizer.thenRun (familyRig F sel)):=by
  obtain ⟨A,t,files⟩:=FamilyFile.files F sel
  let P:=fun n=>100*(n+2)^2+1+A*(n+2)^t
  have poly:PolyBound P:=by
    let f:=PolyBound.identity.add (PolyBound.constant 2)
    exact ((((PolyBound.constant 100).mul (f.pow 2)).add (PolyBound.constant 1)).add ((PolyBound.constant A).mul (f.pow t)))
  obtain ⟨C,e,cap⟩:=poly
  refine ⟨C,e,?_⟩;intro w g s
  let x:=Fields.word s.spelling;let y:=Fields.word (listedFile s)
  have right:=files y
  change (familyRig F sel).Has y (Fields.word (FamilyFile.original F sel (Fields.word (listedFile s)))) (A*(y.1+1)^t) at right
  rw [correct s] at right
  have link:=then_run normalizer (familyRig F sel) x y (Fields.word s.records) _ _ (listed_source s) right
  obtain ⟨u,fee,halt,at0,data⟩:=link;refine ⟨u,fee.trans (le_trans ?_ (cap s.budget)),halt,at0,data⟩
  have a:x.1+w+2≤s.budget+2:=by change s.spelling.length+w+2≤s.spelling.length+w+SelectedIndex.count s.cut+2;omega
  have b:y.1+1≤s.budget+2:=by change (listedFile s).length+1≤s.spelling.length+w+SelectedIndex.count s.cut+2;rw [listedFile,Source.spelling,List.length_append];simp [Fields.unary];omega
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 2)) _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b t))

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.family_raw
