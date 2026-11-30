import Paper7.CircuitOracleCountStreams

/-! Physical answer transfer and removal of the previous submitted
word. The erasure returns the query head to its true origin, preserves
the entire read-only input and every register head, and leaves all
already written answer digits on a separate tape. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Streams
open WordSimulation.MultiTape

theorem keep_cell (v : ℤ→Fin 2→Bool) (z pos : ℤ) (b : Fin 2) :
    (if z=pos then v pos b else v z b)=v z b := by split <;> simp_all

theorem port_head (x : Input) (s : State r p) : (physical x s).head (port r)=(s.reversed.length:ℤ) := rfl
theorem port_tape (x : Input) (s : State r p) : (physical x s).tape (port r)=outTape s.reversed := rfl

theorem different (i : Fin n) : Fin.last n≠i.castSucc := fun h=>by have e := congrArg Fin.val h;change n=i.val at e;omega

theorem other_head (x : Input) (s : State r p) (w : Word) (j : Fin (T r)) (h : j≠port r) :
    (physical x s).head j=(physical x {s with reversed:=w}).head j := by
  revert h
  refine Fin.cases (fun _=>rfl) (fun t=>?_) j
  refine Fin.cases (fun h=>False.elim (h rfl)) (fun _ _=>rfl) t

theorem other_tape (x : Input) (s : State r p) (w : Word) (j : Fin (T r)) (h : j≠port r) :
    (physical x s).tape j=(physical x {s with reversed:=w}).tape j := by
  revert h
  refine Fin.cases (fun _=>rfl) (fun t=>?_) j
  refine Fin.cases (fun h=>False.elim (h rfl)) (fun _ _=>rfl) t

theorem saved_answer (x : Input) (s : State r p) (out : Word) (i : Fin p) (b : Bool) :
    let C := active x s out
    applyAction (answer (read C) (retain (read (physical x s)) i) b) C=wiping x {s with pc:=i} (b::out) := by
  apply ReductionLanguages.config_ext
  · rfl
  · funext j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp [applyAction,answer,active,wiping,headTape,displacement]
    · by_cases hit : j=port r <;> simp [applyAction,answer,active,wiping,behind,headTape,retain,hit,displacement,physical]
      omega
  · funext j z h
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp [applyAction,answer,active,wiping,headTape,outTape]
    · simp only [applyAction,answer,active,wiping,headTape,inside,behind,retain]
      exact keep_cell ((physical x s).tape j) z ((physical x s).head j) h

theorem presence (x : Input) (s : State r p) (out : Word) :
    read (wiping x s out) (.inr ((port r).castSucc,1))=(!s.reversed.isEmpty) := by
  change (wiping x s out).tape _ ((wiping x s out).head _) 1=_
  simp only [wiping,headTape,inside,behind,port_head,port_tape]
  cases e : s.reversed with
  | nil => rfl
  | cons b tail => simp [outTape]

theorem wipe_command (c : Code r p) (x : Input) (s : State r p) (out : Word) :
    (machine c).command (wiping x s out)=.localOp (clean (read (wiping x s out)) (!s.reversed.isEmpty)) := by
  apply (dispatch ..).trans
  have mark : read (wiping x s out) (.inl (Fin.last _))=true := by simp [WordSimulation.MultiTape.read,wiping,headTape]
  simp only [choose,mark,if_true,presence]

theorem popped (b : Bool) (w : Word) (z : ℤ) (h : Fin 2) :
    (if z=(w.length:ℤ) then false else outTape (b::w) z h)=outTape w z h := by
  by_cases hit : z=(w.length:ℤ)
  · simp [hit,blank _ _ le_rfl]
  · simp [hit,outTape]

theorem erasing (x : Input) (s : State r p) (out : Word) (b : Bool) (tail : Word) (word : s.reversed=b::tail) :
    let C := wiping x s out
    applyAction (clean (read C) true) C=wiping x {s with reversed:=tail} out := by
  apply ReductionLanguages.config_ext
  · funext j
    refine Fin.lastCases ?_ (fun i=>?_) j <;> simp [applyAction,clean,wiping,headTape,behind,WordSimulation.MultiTape.read,physical]
  · funext j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp [applyAction,clean,wiping,headTape,displacement,different]
    · by_cases eq : j=port r
      · subst j;simp [applyAction,clean,wiping,headTape,behind,port_head,word,displacement];omega
      · simpa [applyAction,clean,wiping,headTape,behind,eq,displacement] using other_head x s tail j eq
  · funext j z h
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp only [applyAction,clean,wiping,headTape,outside,different,and_false,if_false,WordSimulation.MultiTape.read,Sum.elim_inr]
      exact keep_cell (outTape out) z out.length h
    · by_cases eq : j=port r
      · subst j
        simpa [applyAction,clean,wiping,headTape,behind,port_tape,port_head,word] using popped b tail z h
      · have kept := keep_cell ((physical x s).tape j) z ((physical x s).head j) h
        have same := congrArg (fun f : ℤ→Fin 2→Bool=>f z h) (other_tape x s tail j eq)
        simpa [applyAction,clean,wiping,headTape,behind,WordSimulation.MultiTape.read,eq] using kept.trans same

theorem cleared (x : Input) (s : State r p) (out : Word) :
    let C := wiping x s out
    applyAction (clean (read C) false) C=active x s out := by
  apply ReductionLanguages.config_ext
  · funext j
    refine Fin.lastCases ?_ (fun i=>?_) j <;> simp [applyAction,clean,wiping,headTape,active,behind,WordSimulation.MultiTape.read]
  · funext j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp [applyAction,clean,wiping,headTape,active,displacement,different]
    · by_cases eq : j=port r <;> simp [applyAction,clean,wiping,headTape,active,behind,eq,displacement]
  · funext j z h
    change (if z=_ then _ else _)=_
    simpa [applyAction,clean,wiping,headTape,active,behind,WordSimulation.MultiTape.read] using
      keep_cell ((wiping x s out).tape j) z ((wiping x s out).head j) h

end Paper7.CircuitLanguages.Relativized.Counter.Streams
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Streams.saved_answer
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Streams.erasing
