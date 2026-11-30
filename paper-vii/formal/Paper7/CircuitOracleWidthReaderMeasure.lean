import Paper7.CircuitOracleWidthReaderSuffix
import Paper7.CircuitOracleWidthReaderNumber

/-! Count the retained row from its actual position beyond the binary
width field. Rewind by precisely the number of row bits visited and
retain the arbitrary computed width in its own register. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Suffix
open WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode.Stmt CountBank

def boundary (p n w h : ℕ) : Data 13 := ⟨p,(bank n w h (empty [])).reg,[]⟩

theorem first (l x : Word) (A : Word→Bool) (w : ℕ) :
    Runs (.ofCode (scan (fun _=>none) both)) (Fields.word (l++x)) A
      (boundary l.length 0 w 0) (boundary (l.length+x.length) x.length w x.length) x.length := by
  let src:=Fields.word x
  let d:=boundary 0 0 w 0
  let S (i : ℕ):=(scanned src (fun _=>none) both d i).atPC (0:Fin 1)
  have path (i : ℕ) (inside : i≤x.length) :
      steps (scan (fun _=>none) both) (Fields.word (l++x)) A (shift l (S 0)) i=shift l (S i) := by
    induction i with
    | zero=>rfl
    | succ i ih=>
      rw [steps,ih (by omega),tick _ l x A _ (Nat.cast_nonneg i)]
      exact congrArg (shift l) (scan_step src A _ _ d i (show i<x.length by omega))
  have blank (j : ℕ) : ((sourceWord src).take j).filterMap (fun _=>none : Bool→Option Bool)=[] :=
    List.filterMap_eq_nil_iff.mpr (by simp)
  have eq (j : ℕ) : shift l (S j)=(boundary (l.length+j) j w j).atPC (0:Fin 1) := by
    simp only [shift,S,Data.atPC,scanned,d,boundary,blank,List.append_nil,Nat.cast_add,add_comm (j:ℤ)]
    congr 1
    funext i
    fin_cases i <;> simp +decide [bank,outer,Placement.fill,layout,WordSimulation.MultiTape.Placement.Layout.prefix,empty]
  have done:=path x.length le_rfl
  rw [eq,eq,Nat.add_zero] at done
  refine ⟨(0:Fin 1),x.length,le_rfl,done,?_⟩
  change (if RawWriter.sourceCell (Fields.word (l++x)) ((l.length+x.length:ℕ):ℤ) 1 then Event.move _ else .stop)=.stop
  have last : RawWriter.sourceCell (Fields.word (l++x)) ((l.length+x.length:ℕ):ℤ) 1=false := by
    simpa only [Fields.word,List.length_append] using after_cell (Fields.word (l++x))
  rw [last];rfl

theorem counted (l x : Word) (A : Word→Bool) (w : ℕ) :
    Runs measureInput (Fields.word (l++x)) A (boundary l.length 0 w 0)
      (boundary l.length x.length w 0) (2*x.length+1) := by
  let end_:=boundary (l.length+x.length) x.length w x.length
  have cost : end_.regs 12=x.length := rfl
  have back : rewound end_ 12 (end_.regs 12)=boundary l.length x.length w 0 := by
    rw [cost]
    simp only [rewound,end_,boundary,Nat.cast_add,add_sub_cancel_right]
    congr 1
    funext i;fin_cases i <;> simp +decide [bank,outer,Placement.fill,layout,WordSimulation.MultiTape.Placement.Layout.prefix,empty]
  have R:=rewind_end (Fields.word (l++x)) A end_ (12:Fin 13)
  rw [back,cost] at R
  have next : Runs (.ofCode (rewind (12:Fin 13))) (Fields.word (l++x)) A end_ (boundary l.length x.length w 0) x.length :=
    ⟨(0:Fin 1),R⟩
  apply run_more (run_join (first l x A w) next)
  omega

theorem decoded_boundary (p w : ℕ) : WidthReader.data p w 0=boundary p 0 w 0 := by
  unfold WidthReader.data boundary
  congr 1
  funext i;fin_cases i <;> rfl

end Paper7.CircuitLanguages.Relativized.Counter.Suffix
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Suffix.counted
