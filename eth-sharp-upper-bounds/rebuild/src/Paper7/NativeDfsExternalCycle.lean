import Paper7.NativeDfsCallbackController

/-! One complete physical state update invokes the real file program,
brings its workspace back to the fixed origin, replaces the old file,
and reads the new status. Its space bound is independent of the
running time of the invoked program. -/
namespace Paper7.NativeDfsControl.Exchange.Controller
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open CircuitLanguages.Preparation.Scratch CircuitLanguages.Preparation.Scratch.Map
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem travel (D:Decider) (o:Fin D.k) (b:Fin (FixedOrigin.binary D o).q→Bool)
    (p:Mode) (x y next:Bits) (g:Bool) (t:ℕ)
    (local_:run real (state p 0 (atHome x y)) t=state (verdict g) 0 (atHome next [])):
    ∃u≤t,Contained (table D o) (Sequential.leftState b (stage D.k p x y)) u t ∧
      run (table D o) (Sequential.leftState b (stage D.k p x y)) u=
        Sequential.leftState b (stage D.k (verdict g) next []):=by
  let A:=stage D.k p x y;let B:=stage D.k (verdict g) next []
  have moved:run (host D.k) A t=B:=(Placement.run_fill (ports D.k) (.refl 2) real (quiet D.k 7) _ t).trans (congrArg (large D.k) local_)
  have span:=Subroutine.placed_bound (ports D.k) (.refl 2) real (quiet D.k 7) (state p 0 (atHome x y)) t 0 t
    (fun _ _=>⟨le_rfl,le_rfl⟩) (local_space p (atHome x y) t)
  have contained_:Contained (host D.k) A t t:=by simpa only [Nat.zero_max] using span
  obtain ⟨u,hu,space,arrive⟩:=Subroutine.approach (wiring D o) (host D.k) (FixedOrigin.binary D o).machine b A t t
    (moved.symm ▸ placed_stop D.k g next []) contained_
  exact ⟨u,hu,space,arrive.trans (congrArg (Sequential.leftState b) moved)⟩

def source (h:Bool) (x:Bits):Bits:=record (h::x)
def callPrice (x y:Bits) (t:ℕ):ℕ:=28*((false::x).length+(true::y).length+t+1)+2
def fee (x y:Bits) (t:ℕ):ℕ:=callPrice x y t+sweepTime (source false x) (source false y)+2
def room (x y:Bits) (w:ℕ):ℕ:=max (16*((false::x).length+(true::y).length+w+1)) (sweepTime (source false x) (source false y)+2)

theorem source_length (bit:Bool) (x:Bits):(source bit x).length=2*(x.length+1)+1:=by
  simp only [source,record,List.length_append,pairs_size,List.length_cons,List.length_nil]

theorem round_ (D:Decider) (o:Fin D.k) (b:Fin (FixedOrigin.binary D o).q→Bool)
    (x y:Bits) (h:Bool) (t W:ℕ)
    (response:let C:=run D.machine (D.initial (Fields.word (false::x))) t
      D.stopped C ∧ C.head o=0 ∧ ∀z l,C.tape o z l=Relativized.RawWriter.sourceCell (Fields.word (h::y)) z l)
    (space:Contained D.machine (D.initial (Fields.word (false::x))) t W):
    ∃u≤fee x y t,∃c,Contained (table D o) (Sequential.leftState b (stage D.k issue (source false x) [])) u (room x y W) ∧
      run (table D o) (Sequential.leftState b (stage D.k issue (source false x) [])) u=
        Sequential.leftState c (stage D.k (verdict h) (source h y) []):=by
  let P:=wiring D o;let L:=host D.k;let R:=FixedOrigin.binary D o
  let A:=stage D.k issue (source false x) [];let cool:=stage D.k stamp (source false x) (source h y)
  obtain ⟨v,cost,halt,home,tapes,_,used⟩:=FixedOrigin.ordinary D o (false::x) (h::y) t W response space
  let S:=run R.machine (R.initial (Fields.word (source false x))) v
  have fixed_:Subroutine.enter P A=R.initial (Fields.word (source false x)):=transferred D o _
  have return_:Subroutine.leave P A.register S=cool:=backed D o _ _ A.register S home tapes
  let H:=16*((false::x).length+(h::y).length+W+1)
  obtain ⟨u,hu,within,returned⟩:=Subroutine.bounded P L R.machine b A v H (placed_stop D.k false _ []) rfl (by rw [fixed_];exact halt)
    (by rw [fixed_];exact used)
  rw [fixed_,show Subroutine.leave P A.register (run R.machine _ v)=cool from return_] at returned
  let l:=sweepTime (source false x) (source h y)+2
  obtain ⟨u',hu',next,arrive⟩:=travel D o S.register stamp (source false x) (source h y) (source h y) h l (all_moved _ h y)
  have full:=Subroutine.joined_space (table D o) _ _ u u' H l returned within next
  have same:l=sweepTime (source false x) (source false y)+2:=by unfold l sweepTime width;rw [source_length h,source_length false y]
  refine ⟨u+u',?_,S.register,?_,?_⟩
  · change u+u'≤28*((false::x).length+(true::y).length+t+1)+2+sweepTime _ _+2
    simp only [List.length_cons] at cost ⊢;omega
  · change Contained _ _ _ (max H (sweepTime _ _+2));rw [←same];exact full
  · exact (Sequential.run_add (table D o) _ u u').trans ((congrArg (fun a=>run (table D o) a u') returned).trans arrive)

end Paper7.NativeDfsControl.Exchange.Controller
#print axioms Paper7.NativeDfsControl.Exchange.Controller.round_
