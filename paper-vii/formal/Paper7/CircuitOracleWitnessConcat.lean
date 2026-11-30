import Paper7.CircuitLanguagePhysicalPair

/-! Concatenate two genuine two-track files using the payload states of the
existing three-tape writer. The destination is freshly placed, occupied and
rewound even when both inputs are empty. -/
namespace Paper7.CircuitLanguages.Preparation.ConcatMedia
open Relativized Counter WordSimulation.MultiTape Placement Sequential ReductionLanguages PairMedia

def origin (x y : Word):=atEnd x y [] 2 0 0
def finish (x y : Word):=frame x y (x++y) 5 x.length y.length 0
def fee (x y : ℕ):=2*x+2*y+3

theorem done_ (x y : Word):run PairMedia.machine (origin x y) (fee x.length y.length)=finish x y ∧
    PairMedia.machine.table[code (read (finish x y))]=none:=by
  have ax:x.length≤x.length:=le_rfl
  have ay:y.length≤y.length:=le_rfl
  have lhs:=x_pass x y [] x.length ax
  have rhs:=y_pass x y x y.length ay
  simp only [List.take_length,List.nil_append] at lhs rhs
  have path:=join (join (join (join (join lhs (swap x y x)) rhs) (spin x y (x++y))) (PairMedia.reverse_output x y (x++y) (x++y).length le_rfl)) (stop x y (x++y))
  refine ⟨?_,?_⟩
  · rw [show fee x.length y.length=x.length+1+y.length+1+(x++y).length+1 by simp [fee];omega];exact path
  · rw [finish,table];simp +decide [choice,PairMedia.route]

def joiner (D : Decider) (a b : Fin D.k) (dif:a≠b):=pipe (extended D 1)
  (Placement.machine (PairMedia.layout a b dif) (Layout.refl 2) PairMedia.machine) (glyph 2) 0
def output (D : Decider) (a b : Fin D.k) (dif:a≠b):Fin (joiner D a b dif).k:=Fin.last D.k

theorem joined (D : Decider) (a b : Fin D.k) (diff:a≠b) (x q y : Input) (n : ℕ)
    (done : D.stopped (run D.machine (D.initial x) n))
    (ha:(run D.machine (D.initial x) n).head a=0) (ta:(run D.machine (D.initial x) n).tape a=RawWriter.sourceCell q)
    (hb:(run D.machine (D.initial x) n).head b=0) (tb:(run D.machine (D.initial x) n).tape b=RawWriter.sourceCell y):
    ∃t≤n+1+fee q.1 y.1,let J:=joiner D a b diff;let C:=run J.machine (J.initial x) t
      J.stopped C ∧ C.head (output D a b diff)=0 ∧ C.tape (output D a b diff)=RawWriter.sourceCell (Fields.word (Fields.bits q++Fields.bits y)):=by
  let E:=extended D 1
  let T:=PairMedia.layout a b diff
  let V:=Placement.machine T (Layout.refl 2) PairMedia.machine
  let C:=run E.machine (E.initial x) n
  let S:=Sequential.transfer (glyph 2) C
  let Z:=run V S (fee q.1 y.1)
  have left:E.stopped C:=by
    apply (stopped_exact (leftLayout D.k 1) _ _ _).mpr
    rw [show C=run (Placement.machine (leftLayout D.k 1) (Layout.refl 2) D.machine) (E.initial x) n from rfl,run_exact,extended_start];exact done
  have seed:restrict T (Layout.refl 2) S=origin (Fields.bits q) (Fields.bits y):=
    congrArg (Sequential.transfer (glyph 2)) (PairMedia.entry D a b diff x q y n ha ta hb tb)
  obtain ⟨ends,halt⟩:=done_ (Fields.bits q) (Fields.bits y)
  simp only [Fields.bits,List.length_ofFn] at ends
  have seen:restrict T (Layout.refl 2) Z=finish (Fields.bits q) (Fields.bits y):=
    (Placement.run_exact ..).trans ((congrArg (fun m=>run PairMedia.machine m (fee q.1 y.1)) seed).trans ends)
  have right:=(stopped_exact T (Layout.refl 2) PairMedia.machine Z).mpr (by rw [seen];exact halt)
  obtain ⟨t,price,stop_,path⟩:=stopped_composition E.machine V (glyph 2) (fun _=>false) (E.initial x) n (fee q.1 y.1) left right
  refine ⟨t,price,stop_,?_,?_⟩
  · change (run (Sequential.machine E.machine V (glyph 2)) (leftState (fun _=>false) (E.initial x)) t).head _=_
    rw [path];exact congrArg (fun m : Config 6 3 2=>m.head 2) seen
  · change (run (Sequential.machine E.machine V (glyph 2)) (leftState (fun _=>false) (E.initial x)) t).tape _=_
    rw [path]
    exact (congrArg (fun m : Config 6 3 2=>m.tape 2) seen).trans (funext (fun z=>funext (fun h=>output_cells _ z h)))

end Paper7.CircuitLanguages.Preparation.ConcatMedia
#print axioms Paper7.CircuitLanguages.Preparation.ConcatMedia.joined


