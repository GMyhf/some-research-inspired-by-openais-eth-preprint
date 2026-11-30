import Paper7.DegreeThreePlaneRealizationClock
import Paper7.DegreeThreePlaneOuterSuppression

/-! A partial realization keeps the permanent vertices and exactly the
unresolved variable signals, clause signals, and right-going rail tails.
At full length, the variable and clause ends and the final rail connections
close every actual directed graph edge. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
open PlaneCross OuterSkeleton
open scoped Classical
variable {p:PlaneCross.Address.Input}
abbrev Bank (p:PlaneCross.Address.Input):=OuterSkeleton.Address p.T
abbrev Gate (p:PlaneCross.Address.Input):=Occurrence.Label p.n p.m
abbrev setup (p:PlaneCross.Address.Input):=Base.wired p.n p.m
def births (p:PlaneCross.Address.Input) (t:ℕ):List (Time p):=(PlaneCross.Address.old p t).map (clock p ∘ PlaneCross.Address.rank p)
theorem births_succ (p:PlaneCross.Address.Input) (t:PlaneCross.Address.A p):births p (t.val+1)=clock p t::births p t.val:=by
  simp [births,PlaneCross.Address.old_succ]
def clauseIn (p:PlaneCross.Address.Input) (i:Time p):Bank p:=.base ((setup p).G.src ((setup p).signal (clause p i)))
def clauseOut (p:PlaneCross.Address.Input) (i:Time p):Bank p:=.base ((setup p).G.dst ((setup p).signal (clause p i)))
def clauseStart (p:PlaneCross.Address.Input) (t:ℕ) (i:Time p):Bank p:=if i.val<t then .half true i 3 else clauseIn p i
def visible (t k:ℕ):Bank p→Prop
  | .base _=>True
  | .half _ i _=>i.val<t
  | .inside c _=>c.val<k
  | .pin ..=>False

def ends {V E:Type} (G:Graph V E) (pos:V→Bank p) (e:E):Bank p×Bank p:=(pos (G.src e),pos (G.dst e))
def arrives (r:Fin 4) (a b:Bank p):Prop:=Follow p.T (dir r a b).1 (dir r a b).2
abbrev Tail (p:PlaneCross.Address.Input):=Time p→Fin 4→Bank p

structure State (p:PlaneCross.Address.Input) (t k:ℕ) {ps:List (Gate p)} (s:Growing.State (setup p) ps)
    (ids:List (Time p)) (tail:Tail p) where
  pos:s.net.V↪Bank p
  drawn:∀v,visible t k (pos v)
  length_:ids.length=ps.length
  variable_:∀v:Fin p.n,ends s.net.G pos (s.ports ((setup p).signal (.inl v)))=
    (Outer.left p.T t v,.base (Base.variable_ v 1))
  clause_:∀i,ends s.net.G pos (s.ports ((setup p).signal (clause p i)))=(clauseStart p t i,clauseOut p i)
  rail_:∀(j:Fin ps.length) (hj:j.val < ids.length) (r:Fin 4),ends s.net.G pos (s.tracks (j,r))=
    dir r (tail (ids[j.val]'hj) r) (.half true (ids[j.val]'hj) r)
  resolved:∀e,(∀v,e≠s.ports ((setup p).signal (.inl v)))→(∀i,e≠s.ports ((setup p).signal (clause p i)))→
    (∀j r,e≠s.tracks (j,r))→Follow p.T (pos (s.net.G.src e)) (pos (s.net.G.dst e))

theorem occurrence_surj (p:PlaneCross.Address.Input):Function.Surjective (OuterSkeleton.occurrence p.T):=by
  intro z
  let a:Time p:=(finProdFinEquiv z).cast (Nat.mul_comm ..)
  obtain ⟨i,eq⟩:=(addresses p.T).surjective a
  refine ⟨i,?_⟩
  apply finProdFinEquiv.injective;unfold OuterSkeleton.occurrence;rw [Equiv.apply_symm_apply]
  apply Fin.ext;exact congrArg (Fin.val : Time p→ℕ) eq
def empty (p:PlaneCross.Address.Input) (tail:Tail p):State p 0 0 (Growing.empty (setup p)) [] tail where
  pos:=⟨Site.base,fun _ _ h=>Site.base.inj h⟩
  drawn _:=trivial
  length_:=rfl
  variable_ v:=by rw [Outer.left_zero];rfl
  clause_ i:=by change (_,_)=(if i.val<0 then _ else _,_);rw [if_neg (Nat.not_lt_zero _)];rfl
  rail_ j:=Fin.elim0 j
  resolved:=by
    intro e var cls _
    apply Walk.one;apply Step.fixed;intro l
    rcases l with v|z
    · exact var v
    · obtain ⟨i,eq⟩:=occurrence_surj p z
      subst z;exact cls i

theorem State.permanent {t k:ℕ} {ps:List (Gate p)} {s:Growing.State (setup p) ps} {ids tail}
    (S:State p t k s ids tail) (v:s.net.V):¬(S.pos v).temporary:=by
  have h:=S.drawn v
  cases e:S.pos v <;>simp [e,visible,Site.temporary] at h ⊢
theorem State.complete {k:ℕ} {ps:List (Gate p)} {s:Growing.State (setup p) ps} {ids tail}
    (S:State p (3*p.m) k s ids tail) (live:p.T.Live)
    (finish:∀i r,arrives r (tail i r) (.half true i r)) (e:s.net.E):
    Follow p.T (S.pos (s.net.G.src e)) (S.pos (s.net.G.dst e)):=by
  by_cases v:∃a,e=s.ports ((setup p).signal (.inl a))
  · obtain ⟨a,rfl⟩:=v
    have eq_:=S.variable_ a
    change Follow p.T (ends s.net.G S.pos _).1 (ends s.net.G S.pos _).2
    rw [eq_];exact .one (Outer.outlet p.T a live)
  by_cases c:∃i,e=s.ports ((setup p).signal (clause p i))
  · obtain ⟨i,rfl⟩:=c
    have eq_:=S.clause_ i
    change Follow p.T (ends s.net.G S.pos _).1 (ends s.net.G S.pos _).2
    rw [eq_,clauseStart,if_pos i.isLt];exact .one (.clauseOut i)
  by_cases z:∃j r,e=s.tracks (j,r)
  · obtain ⟨j,r,rfl⟩:=z
    have hj:j.val < ids.length:=S.length_.symm ▸ j.isLt
    have eq_:=S.rail_ j hj r
    change Follow p.T (ends s.net.G S.pos _).1 (ends s.net.G S.pos _).2
    rw [eq_];exact finish _ r
  · exact S.resolved e (fun a h=>v ⟨a,h⟩) (fun i h=>c ⟨i,h⟩) (fun j r h=>z ⟨j,r,h⟩)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.empty
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.State.complete

