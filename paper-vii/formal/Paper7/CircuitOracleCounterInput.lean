import Paper7.CircuitOracleCounterMacros

/-! A fixed one-state loop scans the original binary input, optionally
emitting and counting every visited cell. A second loop physically
rewinds the input head against its saved measured length. -/
namespace Paper7.CircuitLanguages.Relativized.Counter

def sourceWord (x : ReductionLanguages.Input) : Word := List.ofFn x.2

def scan (out : Bool→Option Bool) (count : Fin r→Bool) : Code r 1 :=
  ⟨0,0,fun _ sn => if sn.present then .move ⟨0,.right,fun j => if count j then .right else .stay,out sn.value⟩ else .stop⟩

def scanned (x : ReductionLanguages.Input) (out : Bool→Option Bool) (count : Fin r→Bool) (d : Data r) (t : ℕ) : Data r :=
  ⟨t,fun j => d.regs j+if count j then t else 0,d.word++((sourceWord x).take t).filterMap out⟩

theorem at_cell (x : ReductionLanguages.Input) (t : ℕ) (live : t<x.1) :
    RawWriter.sourceCell x (t:ℤ) 0=x.2 ⟨t,live⟩ ∧ RawWriter.sourceCell x (t:ℤ) 1=true := by
  simp [RawWriter.sourceCell,live]

theorem after_cell (x : ReductionLanguages.Input) :
    RawWriter.sourceCell x (x.1:ℤ) 1=false := by simp [RawWriter.sourceCell]

theorem scan_step (x : ReductionLanguages.Input) (A : Word→Bool) (out : Bool→Option Bool) (count : Fin r→Bool)
    (d : Data r) (t : ℕ) (live : t<x.1) :
    tick (scan out count) x A ((scanned x out count d t).atPC 0)=(scanned x out count d (t+1)).atPC 0 := by
  have inside : t<(sourceWord x).length := by simpa [sourceWord] using live
  have digit : (sourceWord x)[t]=x.2 ⟨t,live⟩ := List.getElem_ofFn ..
  have v := at_cell x t live
  simp only [tick,scan,snapshot,Data.atPC,scanned,v,if_true,edit,Move.int,Move.code,
    WordSimulation.MultiTape.displacement,Nat.cast_add,Nat.cast_one,List.take_succ_eq_append_getElem inside,
    List.filterMap_append,digit]
  cases z : out (x.2 ⟨t,live⟩) <;> simp [emit,z]
  all_goals funext j;cases count j <;> simp [Move.nat,Nat.add_assoc]

theorem scan_end (x : ReductionLanguages.Input) (A : Word→Bool) (out : Bool→Option Bool) (count : Fin r→Bool)
    (d : Data r) (start : d.cursor=0) :
    Ends (scan out count) x A d
      ⟨x.1,fun j => d.regs j+if count j then x.1 else 0,d.word++(sourceWord x).filterMap out⟩ 0 x.1 := by
  have run (t : ℕ) (bound : t≤x.1) :
      steps (scan out count) x A (d.atPC 0) t=(scanned x out count d t).atPC 0 := by
    induction t with
    | zero => simp [steps,scanned,Data.atPC,start]
    | succ t ih => rw [steps,ih (by omega),scan_step _ _ _ _ _ _ (by omega)]
  refine ⟨x.1,le_rfl,?_,?_⟩
  · have take_all : (sourceWord x).take x.1=sourceWord x := List.take_of_length_le (by simp [sourceWord])
    simpa only [scanned,take_all] using run x.1 le_rfl
  · simp [scan,snapshot,Data.atPC,after_cell]

def rewind (i : Fin r) : Code r 1 := ⟨0,0,fun _ sn => if sn.zero i then .stop else
  .move ⟨0,.left,fun j => if j=i then .left else .stay,none⟩⟩

def rewound (d : Data r) (i : Fin r) (t : ℕ) : Data r :=
  ⟨d.cursor-t,fun j => if j=i then d.regs i-t else d.regs j,d.word⟩

theorem rewind_step (x : ReductionLanguages.Input) (A : Word→Bool) (d : Data r) (i : Fin r) (t : ℕ) (live : t<d.regs i) :
    tick (rewind i) x A ((rewound d i t).atPC 0)=(rewound d i (t+1)).atPC 0 := by
  have nz : d.regs i-t≠0 := by omega
  simp [tick,rewind,snapshot,Data.atPC,rewound,nz,edit,Move.int,Move.code,WordSimulation.MultiTape.displacement,emit]
  constructor
  · omega
  · funext j
    by_cases eq : j=i <;> simp [eq,Move.nat,Nat.sub_sub]

theorem rewind_end (x : ReductionLanguages.Input) (A : Word→Bool) (d : Data r) (i : Fin r) :
    Ends (rewind i) x A d (rewound d i (d.regs i)) 0 (d.regs i) := by
  have run (t : ℕ) (bound : t≤d.regs i) : steps (rewind i) x A (d.atPC 0) t=(rewound d i t).atPC 0 := by
    induction t with
    | zero =>
      simp [steps,rewound,Data.atPC]
      funext j
      by_cases eq : j=i <;> simp [eq]
    | succ t ih => rw [steps,ih (by omega),rewind_step _ _ _ _ _ (by omega)]
  exact ⟨d.regs i,le_rfl,run _ le_rfl,by simp [rewind,snapshot,rewound,Data.atPC]⟩

end Paper7.CircuitLanguages.Relativized.Counter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.scan_end
#print axioms Paper7.CircuitLanguages.Relativized.Counter.rewind_end
