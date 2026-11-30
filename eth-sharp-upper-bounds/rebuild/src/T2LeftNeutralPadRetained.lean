import T2LeftNeutralPadMachine
import NativeModeUnadvised

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive NativeDfsLeaf.OwnerFile PermissionCoordinateInput
open NativeDfsActive.History (maximum declarationSize)
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata

/-- Pad by retained precision parameter d, which can exceed the number
of columns in the compact source query. -/
def precisionPad (a : Environment) : Padded := ⟨a,a.d⟩

theorem precision_guards (a : Environment) (hn : 0<a.d) (prec : a.p=a.d+1) :
    0<(precisionPad a).graph.E ∧ (precisionPad a).graph.p≤1*((precisionPad a).graph.E+1) := by
  change 0<a.graph.E+a.d ∧ a.p≤1*(a.graph.E+a.d+1)
  omega

def precisionEnv (a : Environment) : Environment :=
  {a with s := a.graph.E+a.d, delta := maximum (precisionPad a).graph}

theorem precisionEnv_original (a : Environment) :
    (localJob (precisionEnv a).graph (precisionEnv a).localEval).original =
      (localJob a.graph a.localEval).original := by
  rw [native_mask_value_sum (precisionEnv a),native_mask_value_sum a]
  rfl

structure RetainedPrecisionRun where
  a : Environment
  positive : 0<a.d
  prec : a.p=a.d+1
  scale : (precisionPad a).graph.s=(precisionPad a).graph.E
  degree : (precisionPad a).graph.delta=maximum (precisionPad a).graph

def RetainedPrecisionRun.padded (u : RetainedPrecisionRun) : Padded := precisionPad u.a

def RetainedPrecisionRun.raw (u : RetainedPrecisionRun) : NativeDfsActive.History.Raw.Input :=
  ⟨localJob u.padded.graph u.padded.eval,
    (precision_guards u.a u.positive u.prec).1,u.scale,u.degree⟩

def RetainedPrecisionRun.result (u : RetainedPrecisionRun) : List Bool :=
  words u.a.p (u.a.d+1) (finiteReads u.a.p (u.a.d+1)
    (localJob u.a.graph u.a.localEval).original)

def makePrecisionRun (a : Environment) (hn : 0<a.d) (prec : a.p=a.d+1) :
    RetainedPrecisionRun :=
  ⟨precisionEnv a,hn,prec,rfl,rfl⟩

theorem precision_run_result (a : Environment) (hn : 0<a.d) (prec : a.p=a.d+1) :
    (makePrecisionRun a hn prec).result =
      words a.p (a.d+1) (finiteReads a.p (a.d+1) (localJob a.graph a.localEval).original) := by
  change words a.p (a.d+1) (finiteReads a.p (a.d+1)
    (localJob (precisionEnv a).graph (precisionEnv a).localEval).original)=_
  rw [precisionEnv_original]

theorem measured_precision_raw :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b : Nat,
      ∀ (u : RetainedPrecisionRun) (k L : Nat), SourceSyntax u.a k L →
      let P := A*(u.padded.graph.E+u.padded.graph.ell+declarationSize u.padded.graph+1)^e
      let U := B*(NativeVertexCall.inputCap u.padded.graph+1)^b
      ∃ t : Nat,
        (t:ℝ) ≤ (P:ℝ)*(((2^(max (L*k) 1)+1)*U:Nat)+1:ℝ)*
          (2:ℝ)^((K:ℝ)*CircuitBlocks.fee u.padded.graph.E (maximum u.padded.graph)) ∧
        FileCall.Returns Z o (Fields.word u.raw.source) (Fields.word u.result) t (P+4096*U) := by
  obtain ⟨Z,o,A,e,K,B,b,run⟩ := NativeVertexCall.measured_d1 1
  refine ⟨Z,o,A,e,K,B,b,?_⟩
  intro u k L h
  obtain ⟨t,ht,cert⟩ := run u.raw u.padded.eval (max (L*k) 1)
    (padded_layout u.padded (max (L*k) 1) (padded_source_cap u.padded k L h))
    rfl (Nat.succ_pos u.a.d) (precision_guards u.a u.positive u.prec).2
  refine ⟨t,ht,?_⟩
  change FileCall.Returns Z o (Fields.word u.raw.source)
    (Fields.word (words u.a.p (u.a.d+1) (finiteReads u.a.p (u.a.d+1)
      (localJob u.padded.graph u.padded.eval).original))) t _ at cert
  rwa [padded_jet_exact u.padded] at cert

/-- Positive retained precision p=d+1, without asserting that d=q.n. -/
structure RetainedPrecisionInput where
  a : Environment
  positive : 0<a.d
  prec : a.p=a.d+1

def RetainedPrecisionInput.source (u : RetainedPrecisionInput) : List Bool := u.a.five_source
def RetainedPrecisionInput.run (u : RetainedPrecisionInput) : RetainedPrecisionRun :=
  makePrecisionRun u.a u.positive u.prec
def RetainedPrecisionInput.frame (u : RetainedPrecisionInput) : List Bool := u.run.raw.source

theorem measured_precision_mode_of_compiler
    (build : Computes RetainedPrecisionInput.source RetainedPrecisionInput.frame) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e K B b C d : Nat,
      ∀ (u : RetainedPrecisionInput) (k L : Nat), SourceSyntax u.a k L →
      let g := u.run.padded.graph
      let P := A*(g.E+g.ell+declarationSize g+1)^e
      let U := B*(NativeVertexCall.inputCap g+1)^b
      let G := C*(u.source.length+1)^d
      ∃ t : Nat,
        (t:ℝ) ≤ (G:ℝ)+1+(P:ℝ)*(((2^(max (L*k) 1)+1)*U:Nat)+1:ℝ)*
          (2:ℝ)^((K:ℝ)*CircuitBlocks.fee g.E (maximum g)) ∧
        FileCall.Returns Z o (Fields.word u.source)
          (Fields.word (words u.a.p (u.a.d+1) (finiteReads u.a.p (u.a.d+1)
            (localJob u.a.graph u.a.localEval).original))) t (max G (P+4096*U)) := by
  obtain ⟨D,i,C,d,pre⟩ := build
  obtain ⟨V,o,A,e,K,B,b,run⟩ := measured_precision_raw
  refine ⟨call D i V,Preparation.slot i o,A,e,K,B,b,C,d,?_⟩
  intro u k L h
  dsimp only
  obtain ⟨t,ht,tape⟩ := pre u
  obtain ⟨v,hv,res⟩ := run u.run k L h
  rw [show u.run.result = _ from precision_run_result u.a u.positive u.prec] at res
  obtain ⟨w,hw,whole⟩ := FileCall.executed D i V o _ _ _ _ _ _ _ tape res
  refine ⟨w,?_,whole⟩
  have hh : (w:ℝ) ≤ t+1+v := by exact_mod_cast hw
  exact hh.trans (add_le_add (add_le_add_right (by exact_mod_cast ht) 1) hv)

#print axioms precision_guards
#print axioms precisionEnv_original
#print axioms precision_run_result
#print axioms measured_precision_raw
#print axioms measured_precision_mode_of_compiler
end SharpETH.Compact.NeutralPadding