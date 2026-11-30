import Paper7.DegreeThreePlaneCertificate

/-! Straight finite plane drawings as a special case of the polygonal
definition. Local patches can be checked on their physical endpoint
numbers before being joined to surrounding paths. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing
variable {V E:Type} (G:Graph V E) (p:V→Point)
def atEdge (e:E) (v:V):Prop:=v=G.src e ∨ v=G.dst e
instance [DecidableEq V] (e:E) (v:V):Decidable (atEdge G e v):=by unfold atEdge;infer_instance
def simpleGuard (e f:E):Prop:=
  let a:=G.src e;let b:=G.dst e;let c:=G.src f;let d:=G.dst f
  apart (p a) (p b) (p c) (p d) ∨
  (atEdge G f a ∧ pin (p a) (p b) (p c) (p d) (p a)) ∨
  (atEdge G f b ∧ pin (p a) (p b) (p c) (p d) (p b))
instance [DecidableEq V] (e f:E):Decidable (simpleGuard G p e f):=by unfold simpleGuard;infer_instance

def plain {p:V→Point}:Node V (fun _:E=>0)→Point:=Sum.elim p (fun x=>Fin.elim0 x.2)
def straight (inj:Function.Injective p) (neq:∀e,G.src e≠G.dst e)
    (clear:∀e v,boxed (p (G.src e)) (p (G.dst e)) (p v)→atEdge G e v)
    (safe:∀e f,e≠f→simpleGuard G p e f):Drawing G:=by
  refine checked G (fun _=>0) (plain (p:=p)) ?_ ?_ ?_ ?_
  · rintro (v|⟨_,j⟩) (w|⟨_,k⟩) eq
    · exact congrArg Sum.inl (inj eq)
    · exact Fin.elim0 k
    · exact Fin.elim0 j
    · exact Fin.elim0 j
  · rintro ⟨e,j⟩;have hj:j=0:=@Subsingleton.elim (Fin 1) _ _ _;subst j
    exact fun eq=>neq e (Sum.inl.inj eq)
  · rintro ⟨e,j⟩ (v|⟨_,k⟩) h
    · have hj:j=0:=@Subsingleton.elim (Fin 1) _ _ _;subst j
      exact (clear e v h).imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact Fin.elim0 k
  · rintro ⟨e,i⟩ ⟨f,j⟩ different
    have hi:i=0:=@Subsingleton.elim (Fin 1) _ _ _;have hj:j=0:=@Subsingleton.elim (Fin 1) _ _ _;subst i;subst j
    have ne:e≠f:=fun eq=>different (by subst f;rfl)
    rcases safe e f ne with h|⟨h,box⟩|⟨h,box⟩
    · exact .inl h
    · exact .inr (.inl ⟨h.imp (congrArg Sum.inl) (congrArg Sum.inl),box⟩)
    · exact .inr (.inr ⟨h.imp (congrArg Sum.inl) (congrArg Sum.inl),box⟩)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.straight
