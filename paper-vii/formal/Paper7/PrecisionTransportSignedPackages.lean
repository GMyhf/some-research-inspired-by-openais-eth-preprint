import Paper7.PrecisionTransportSignedFold
import Paper7.PrecisionTransportArbitraryEquivalence

/-! A numerical program can use the existing compact one-bit-literal
file, or its full signed-magnitude encoding. Both are interpreted as
the same integer straight-line syntax on the original Boolean input.
Only public data is involved in expanding references and constants. -/
noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles.Signed
open NativeBoolean NativeDfsControl NativeDfsControl.Files NativeValueOracle
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
def promoted:Op→Gate
  | .constant b=>.literal false [b]
  | .add a b=>.binary .add a b
  | .sub a b=>.binary .sub a b
  | .mul a b=>.binary .mul a b
theorem promoted_gate (op:Op) (s:ℕ→ℤ):(promoted op).value s=op.value s:=by
  cases op with
  | constant b=>cases b <;>rfl
  | add|sub|mul=>rfl
theorem promoted_run (ops:List Op) (s:ℕ→ℤ):evaluate (ops.map promoted) s=NativeBoolean.run ops s:=by
  induction ops generalizing s with
  | nil=>rfl
  | cons g gs ih=>
    change evaluate (gs.map promoted) (next s (promoted g))=NativeBoolean.run gs (step s g)
    rw [ih];apply congrArg (NativeBoolean.run gs);funext i;cases i with
    | zero=>exact promoted_gate g s
    | succ=>rfl
theorem promoted_legal (base:ℕ) (ops:List Op):Legal base (ops.map promoted)↔Valid base ops:=by
  have one (op:Op) (n:ℕ):(promoted op).Within n↔op.Within n:=by cases op <;>rfl
  constructor
  · intro v i
    have get:=v ⟨i.val,by rw [List.length_map];exact i.isLt⟩
    rw [List.get_eq_getElem,List.getElem_map] at get
    exact (one _ _).mp get
  · intro v i;have idx:i.val<ops.length:=by simpa only [List.length_map] using i.isLt
    rw [List.get_eq_getElem,List.getElem_map];exact (one _ _).mpr (v ⟨i.val,idx⟩)
inductive Package
  | compact (gates:List Op)
  | signed (gates:List Gate)
def Package.short:Package→List Op|.compact ops=>ops|.signed _=>[]
def Package.long:Package→List Gate|.compact _=>[]|.signed gs=>gs
def Package.gates:Package→List Gate|.compact ops=>ops.map promoted|.signed gs=>gs
def Package.normal (x:Package):List Op:=x.short++compile (B_ x.long) 0 x.long
def Package.media (x:Package) (n p:ℕ):Files.Word:=Files.pair (tally p)
  (Files.pair (Fields.bits (BinaryCode.query ⟨n,p,x.short⟩)) (body x.long))
theorem Package.valid_ (x:Package) (base:ℕ) (v:Legal base x.gates):Valid base x.normal:=by
  cases x with
  | compact ops=>simpa only [Package.normal,Package.short,Package.long,compile,List.append_nil] using (promoted_legal base ops).mp v
  | signed gs=>exact valid _ _ gs (fits gs) v
theorem Package.normal_value (x:Package) (s:ℕ→ℤ):NativeBoolean.run x.normal s 0=evaluate x.gates s 0:=by
  cases x with
  | compact ops=>simpa only [Package.normal,Package.short,Package.long,Package.gates,compile,List.append_nil] using congrFun (promoted_run ops s).symm 0
  | signed gs=>exact same_integer (B_ gs) gs (fits gs) s
theorem Package.normal_file (x:Package) (n p:ℕ):
    Fields.bits (BinaryCode.query ⟨n,p,x.short⟩)++Literals.spell (compile (B_ x.long) 0 x.long)=
      Fields.bits (BinaryCode.query ⟨n,p,x.normal⟩):=by
  simp only [BinaryCode.query,BinaryCode.bits_encoded,Literals.spell,Package.normal,Description.write,file,List.flatMap_append,List.append_assoc]
structure Scheme where
  width:ℕ→ℕ
  code:Fin 2→ℕ→Package
def Public_ (C:Scheme):Prop:=(∀b,Prints tally (fun n=>(C.code b n).media n (C.width n))) ∧
  ∀b n,Legal (Evaluation.base n) (C.code b n).gates
def Scheme.normal (C:Scheme):Template:=⟨C.width,fun b n=>(C.code b n).normal⟩
theorem Scheme.normal_public (C:Scheme) (pub:Public_ C):Public C.normal:=by
  refine ⟨(pub.1 0).first,?_,fun b n=>(C.code b n).valid_ _ (pub.2 b n)⟩
  intro b;let l:=fun n=>(C.code b n).long;let media:=pub.1 b
  have ints:=media.second.second.then_ (ordinary.reindex l)
  exact (media.second.first.append ints).congr (fun n=>(C.code b n).normal_file n _)
def genuine (C:Scheme) (S:Addresses.Family):Prop:=∀a:S.Index,
  let x:=Fields.word (S.source a);let y:=Fields.word (S.value a)
  y.1≤C.width x.1 ∧ ∀b,evaluate (C.code b x.1).gates (NativeBoolean.initial (inputPorts x.1) x.2) 0=
    (FiniteThreshold.number (AddressCircuit.track (C.width x.1) y b):ℕ)
def HasSigned (S:Addresses.Family):Prop:=∃C:Scheme,Public_ C ∧ genuine C S
theorem equivalence (S:Addresses.Family):HasSigned S↔HasArithmetic S:=by
  constructor
  · rintro ⟨C,pub,h⟩
    refine ⟨C.normal,C.normal_public pub,?_⟩
    intro a;refine ⟨(h a).1,fun b=>?_⟩
    exact ((C.code b (S.source a).length).normal_value _).trans ((h a).2 b)
  · rintro ⟨D,pub,h⟩
    let C:Scheme:=⟨D.width,fun b n=>.compact (D.body b n)⟩
    refine ⟨C,⟨?_,fun b n=>(promoted_legal _ _).mpr (pub.valid b n)⟩,?_⟩
    · intro b;exact pub.width.both ((pub.constructor b).both (constant _ []))
    · intro a;refine ⟨(h a).1,fun b=>?_⟩
      exact (congrFun (promoted_run (D.body b (S.source a).length) _) 0).trans ((h a).2 b)
theorem same_addresses (S:Addresses.Scope) (T:Addresses.SourceTables S):
    (CountsInFP↔S.all.FP) ∧ (S.all.FP↔HasSigned S.all) ∧ (HasSigned S.all↔CountsInFP):=by
  obtain ⟨a,b,c⟩:=IntegerFiles.same_class S T
  exact ⟨a,b.trans (equivalence _).symm,(equivalence _).trans c⟩
end Paper7.NativeValueOracle.IntegerFiles.Signed
#print axioms Paper7.NativeValueOracle.IntegerFiles.Signed.same_addresses
