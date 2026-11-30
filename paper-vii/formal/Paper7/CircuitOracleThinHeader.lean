import Paper7.CircuitOracleThinWidthSource
import Paper7.CircuitOracleSquareMachine

/-! Emit the canonical tag and payload length on the query port. The
retained source follows a separate width header and every original
row bit is copied from its physical cell in order. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
open CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def front (h : Word) : Stmt Bool 13 :=
  (literal (startWord h)).seq ((emitKept 11 4 5 true).seq (literal (false::h)))
def prelude (h : Word) (n : ℕ) := (startWord h++List.replicate n true)++(false::h)
def fee (h n : ℕ) := h+2+((10*n+3)+(h+2))

theorem prefix_done (h : Word) (n v : ℕ) : Does (front h) (bank n v 0 (empty [])) (fee h.length n)
    (bank n v 0 (empty (prelude h n))) := by
  let s:=bank n v 0 (empty [])
  let a:=bank n v 0 (empty (startWord h))
  let b:=bank n v 0 (empty (startWord h++List.replicate n true))
  have P : Does (literal (startWord h)) s (h.length+2) a := by
    simpa [startWord,s,a,bank,Placement.fill,empty] using print_literal (startWord h) s
  have C : Does (emitKept 11 4 5 true) a (10*n+3) b := kept a _ _ _ _ (by decide) (by decide) (by decide) rfl rfl
  have W:=print_literal (false::h) b
  exact Does.seq P (Does.seq C W)

theorem copied (l x : Word) (A : Word→Bool) (r : Fin k→ℕ) (out : Word) :
    Runs (.ofCode (scan some (fun _=>false))) (Fields.word (l++x)) A ⟨l.length,r,out⟩
      ⟨l.length+x.length,r,out++x⟩ x.length := by
  let src:=Fields.word x
  let d : Data k:=⟨0,r,out⟩
  let S (i : ℕ):=(scanned src some (fun _=>false) d i).atPC (0:Fin 1)
  have path (i : ℕ) (inside : i≤x.length) :
      steps (scan some (fun _=>false)) (Fields.word (l++x)) A (Suffix.shift l (S 0)) i=Suffix.shift l (S i) := by
    induction i with
    | zero=>rfl
    | succ i ih=>
      rw [steps,ih (by omega),Suffix.tick _ l x A _ (Nat.cast_nonneg i)]
      exact congrArg (Suffix.shift l) (scan_step src A _ _ d i (show i<x.length by omega))
  have raw : sourceWord src=x := Fields.bits_word x
  have eq (j : ℕ) : Suffix.shift l (S j)=(⟨l.length+j,r,out++x.take j⟩:Data k).atPC (0:Fin 1) := by
    simp [Suffix.shift,S,scanned,d,Data.atPC,raw,add_comm (j:ℤ)]
  have done:=path x.length le_rfl
  rw [eq,eq] at done
  have exact_ : steps (scan some (fun _=>false)) (Fields.word (l++x)) A ((⟨l.length,r,out⟩:Data k).atPC 0) x.length=
      (⟨l.length+x.length,r,out++x⟩:Data k).atPC 0 := by simpa using done
  refine ⟨(0:Fin 1),x.length,le_rfl,exact_,?_⟩
  have last : RawWriter.sourceCell (Fields.word (l++x)) ((l.length:ℤ)+x.length) 1=false := by
    simpa only [Fields.word,List.length_append,Nat.cast_add] using after_cell (Fields.word (l++x))
  change (if RawWriter.sourceCell (Fields.word (l++x)) ((l.length:ℤ)+x.length) 1 then Event.move _ else .stop)=.stop
  rw [last];rfl

theorem header (h x : Word) : prelude h x.length++x=true::Relativized.header (h++x) := by
  simp only [prelude,startWord,Relativized.header,Fields.unary,List.length_append,List.cons_append,List.append_assoc]
  rw [List.replicate_add h.length x.length]
  simp only [List.append_assoc,List.nil_append]

end Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinQuery.copied
