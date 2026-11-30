import Paper7.CircuitOracleGatePrinterFile
import Paper7.CircuitOracleTaggedVerifier
import Paper7.CircuitOracleCountInitialize

/-! Move the existing file emitter to a real suffix of a larger
physical source. Only the zero-or-positive positions of the suffix
are read. The original bits before it stay on the same tape. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Suffix
open WordSimulation.MultiTape CountBank

def shift (l : Word) (s : State r p) : State r p := {s with input:=s.input+l.length}

theorem cell (l x : Word) (j : ℕ) (b : Fin 2) : RawWriter.sourceCell (Fields.word (l++x)) ((j:ℤ)+l.length) b=
    RawWriter.sourceCell (Fields.word x) (j:ℤ) b := by
  have index : (j:ℤ)+l.length=((l.length+j:ℕ):ℤ) := by omega
  rw [index]
  have L : ¬((l.length+j:ℕ):ℤ)<0 := by omega
  have J : ¬(j:ℤ)<0 := by omega
  rw [RawWriter.sourceCell,if_neg L,RawWriter.sourceCell,if_neg J]
  simp only [Int.toNat_natCast,Fields.word,List.length_append,Nat.add_lt_add_iff_left,List.get_eq_getElem]
  by_cases right : j<x.length
  · simp [right,List.getElem_append_right]
  · simp [right]

theorem view (l x : Word) (s : State r p) (valid : 0≤s.input) :
    snapshot (Fields.word (l++x)) (shift l s)=snapshot (Fields.word x) s := by
  obtain ⟨j,eq⟩:=Int.eq_ofNat_of_zero_le valid
  simp only [snapshot,shift,eq,cell]

theorem tick (c : Code r p) (l x : Word) (A : Word→Bool) (s : State r p) (valid : 0≤s.input) :
    Counter.tick c (Fields.word (l++x)) A (shift l s)=shift l (Counter.tick c (Fields.word x) A s) := by
  rw [Counter.tick,view l x s valid,Counter.tick]
  rw [show (shift l s).pc=s.pc from rfl]
  cases h : c.fetch s.pc (snapshot (Fields.word x) s) with
  | stop=>rfl
  | ask no yes=>rfl
  | move e=>
    simp [edit,shift,Move.int,add_right_comm]

theorem scan_constants (l x : Word) (A : Word→Bool) (r : Fin k→ℕ) (out : Word) :
    Runs (.ofCode (GatePrinter.scanConstants k)) (Fields.word (l++x)) A ⟨l.length,r,out⟩
      ⟨l.length+x.length,r,out++x.flatMap GatePrinter.constant⟩ (2*x.length) := by
  let c:=GatePrinter.scanConstants k
  let src:=Fields.word x
  let S i:=(GatePrinter.copied src r out i).atPC (0:Fin 2)
  have steps_ (i : ℕ) (inside : i≤x.length) :
      steps c (Fields.word (l++x)) A (shift l (S 0)) (2*i)=shift l (S i) := by
    induction i with
    | zero=>rfl
    | succ i ih=>
      have positive : 0≤(S i).input := Nat.cast_nonneg i
      have ok : i<src.1 := by change i<x.length;omega
      have next : 0≤(Counter.tick c src A (S i)).input := by
        have hit := at_cell src i ok
        simp [Counter.tick,c,GatePrinter.scanConstants,S,GatePrinter.copied,Data.atPC,snapshot,hit,edit,Move.int,Move.code,displacement]
      rw [Nat.mul_succ,steps,steps,ih (by omega),tick c l x A (S i) positive,tick c l x A _ next]
      exact congrArg (shift l) (GatePrinter.copy_step src A r out i ok)
  have f:=steps_ x.length le_rfl
  have raw : sourceWord src=x := Fields.bits_word x
  have init : shift l (S 0)=(⟨l.length,r,out⟩ : Data k).atPC 0 := by simp [S,GatePrinter.copied,shift,Data.atPC]
  have final : shift l (S x.length)=(⟨l.length+x.length,r,out++x.flatMap GatePrinter.constant⟩ : Data k).atPC 0 := by
    simp [S,GatePrinter.copied,raw,shift,Data.atPC,add_comm]
  rw [init,final] at f
  refine ⟨(0:Fin 2),2*x.length,le_rfl,f,?_⟩
  change (GatePrinter.scanConstants k).fetch 0 _=.stop
  have absent : RawWriter.sourceCell (Fields.word (l++x)) ((l.length:ℤ)+x.length) 1=false := by
    rw [show (l.length:ℤ)+x.length=((l++x).length:ℤ) by simp]
    exact after_cell (Fields.word (l++x))
  change (if RawWriter.sourceCell (Fields.word (l++x)) ((l.length:ℤ)+x.length) 1 then Event.move _ else .stop)=.stop
  rw [absent];rfl

end Paper7.CircuitLanguages.Relativized.Counter.Suffix
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Suffix.scan_constants
