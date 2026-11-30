import Paper7.CircuitLanguageScratchFiles
import Paper7.CircuitOracleGatePrinterField
import Paper7.ReductionPolynomialSize

/-! Serialize each digit on the actual reusable solver's record tape.
The encoding inserts a present tag before every bit and doubles only
the output instructions, including inside data-dependent loops. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueDigits
open Relativized Counter ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def tagged : Stmt Bool k→Stmt Bool k
  | .skip=>.skip | .inc i=>.inc i | .dec i=>.dec i | .emit b=>(Stmt.emit true).seq (.emit b)
  | .seq a b=>(tagged a).seq (tagged b) | .cond i a b=>.cond i (tagged a) (tagged b)
  | .loop i a=>.loop i (tagged a)
def rep (s : Store Bool k) (out : Word) : Store Bool k:=⟨s.reg,out++Scratch.Map.pairs s.out⟩

theorem translated {c : Stmt Bool k} {s u : Store Bool k} {t : ℕ} (H : Does c s t u) (out : Word) :
    ∃n≤2*t,Does (tagged c) (rep s out) n (rep u out) := by
  induction H with
  | skip s=>exact ⟨1,by decide,Does.skip _⟩
  | inc s i=>exact ⟨1,by decide,Does.inc ..⟩
  | dec s i=>exact ⟨1,by decide,Does.dec ..⟩
  | emit s b=>
    let a:=rep s out
    have f:=Does.emit a true
    have g:=Does.emit {a with out:=a.out++[true]} b
    refine ⟨2,le_rfl,?_⟩
    simpa only [tagged,rep,a,Scratch.Map.pairs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
      List.cons_append,List.nil_append] using Does.seq f g
  | seq _ _ ia ib=>
    obtain ⟨i,li,f⟩:=ia;obtain ⟨j,lj,g⟩:=ib
    exact ⟨_,by omega,Does.seq f g⟩
  | yes z _ ih=>obtain ⟨i,le,g⟩:=ih;exact ⟨_,by omega,Does.yes z g⟩
  | no z _ ih=>obtain ⟨i,le,g⟩:=ih;exact ⟨_,by omega,Does.no z g⟩
  | stop z=>exact ⟨1,by decide,Does.stop z⟩
  | again nz _ _ ia ib=>
    obtain ⟨i,li,f⟩:=ia;obtain ⟨j,lj,g⟩:=ib
    exact ⟨_,by omega,Does.again nz f g⟩

def digits : Stmt Bool 10:=tagged BinaryCounter.numeral
def price (v : ℕ) := 2*BinaryCounter.fee v

theorem field (v : ℕ) (out : Word) : ∃t≤price v,Does digits (GatePrinter.slot v 0 0 out) t
    (GatePrinter.slot v 0 0 (out++Scratch.Map.pairs (Fields.natField v))) := by
  obtain ⟨t,le,g⟩:=BinaryCounter.natural (GatePrinter.slot v 0 0 []) []
  rw [GatePrinter.scratch,GatePrinter.scratch] at g
  obtain ⟨u,lu,f⟩:=translated g out
  refine ⟨u,lu.trans (Nat.mul_le_mul_left 2 le),?_⟩
  simpa +decide [digits,rep,GatePrinter.slot,Scratch.Map.pairs] using f

theorem polynomial : PolyBound price := by
  unfold price BinaryCounter.fee BinaryCounter.digitFee
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul

theorem monotone : Monotone price := by
  intro a b le;unfold price BinaryCounter.fee BinaryCounter.digitFee;gcongr
end Paper7.CircuitLanguages.Preparation.ResidueDigits
#print axioms Paper7.CircuitLanguages.Preparation.ResidueDigits.field
