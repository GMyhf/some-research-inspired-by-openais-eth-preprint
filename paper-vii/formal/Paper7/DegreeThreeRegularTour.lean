import Paper7.DegreeThreeRegularFan
import Paper7.DegreeThreeCycleContract

/-! In a spanning tour the new vertex must follow the middle
connector. Sending it to the first connector would close a proper
three-cycle. Removing the new vertex therefore recovers exactly the
old successor permutation and all of its original allowed arcs. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular.Fan
open Equiv Equiv.Perm
open scoped Classical
variable {V E:Type} [Fintype V] [DecidableEq V] {G:Graph V E}
structure Chain (G:Graph V E) where
  c:Fin 3↪V
  first_:G.adjacent (c 0) (c 1)
  second_:G.adjacent (c 1) (c 2)
  unique0:∀v,G.adjacent (c 0) v→v=c 1
  unique1:∀v,G.adjacent (c 1) v→v=c 2
variable (K:Chain G)
def extend (p:G.Supported):(graph G K.c).Supported:=by
  let f:=p.val
  have hit:f (K.c 1)=K.c 2:=K.unique1 _ (p.property.2 _)
  refine ⟨CycleSplice.added (k:=0) f (K.c 1),CycleSplice.spans f _ p.property.1,?_⟩
  rintro (v|i)
  · rw [CycleSplice.old]
    split_ifs with eq
    · exact (old_apex G K.c _).mpr eq
    · exact (old_old G K.c _ _).mpr (p.property.2 v)
  · have eq:i=Fin.last 0:=Subsingleton.elim _ _;subst i;rw [CycleSplice.at_last,hit]
    exact (apex_old G K.c _).mpr (.inr rfl)
omit [Fintype V] [DecidableEq V] in
theorem ordinary (p:(graph G K.c).Supported) (v:V) (diff:v≠K.c 1):
    ∃y,p.val (.inl v)=.inl y ∧ G.adjacent v y:=by
  have edge:=(p.property.2 (.inl v))
  cases at_:p.val (.inl v) with
  | inl y=>rw [at_] at edge;exact ⟨y,rfl,(old_old G K.c v y).mp edge⟩
  | inr i=>
    have eq:i=0:=Subsingleton.elim _ _;subst i;rw [at_] at edge
    exact (diff ((old_apex G K.c v).mp edge)).elim
omit [Fintype V] [DecidableEq V] in
theorem no_apex:(graph G K.c).adjacent (.inr 0) (.inr 0)→False:=by
  rintro ⟨e|j,h,k⟩
  · cases h
  · fin_cases j;cases k;cases h;cases k
omit [Fintype V] [DecidableEq V] in
theorem enters (p:(graph G K.c).Supported):p.val (.inl (K.c 1))=.inr 0:=by
  let v:=p.val.symm (Sum.inr 0)
  have h:(graph G K.c).adjacent v (.inr 0):=by
    have edge:=p.property.2 v
    rwa [show p.val v=.inr 0 from p.val.apply_symm_apply _] at edge
  have at_:v=.inl (K.c 1):=by
    cases e:v with
    | inl y=>rw [e] at h;exact congrArg Sum.inl ((old_apex G K.c y).mp h)
    | inr i=>have eq:i=0:=Subsingleton.elim _ _;subst i;rw [e] at h;exact (no_apex K h).elim
  rw [←at_];exact p.val.apply_symm_apply _
omit [DecidableEq V] in
theorem room (K:Chain G):3<Fintype.card (V⊕Fin 1):=by
  have size:=Fintype.card_le_of_injective K.c K.c.injective
  rw [Fintype.card_fin] at size;rw [Fintype.card_sum,Fintype.card_fin];omega
omit [DecidableEq V] in
theorem exits (p:(graph G K.c).Supported):p.val (.inr 0)=.inl (K.c 2):=by
  have entry:=enters K p
  have diff:K.c 0≠K.c 1:=fun h=>(by decide:(0:Fin 3)≠1) (K.c.injective h)
  obtain ⟨y,left,edge⟩:=ordinary K p (K.c 0) diff
  have s:=K.unique0 y edge;subst y
  have last_:=p.property.2 (.inr (0:Fin 1))
  cases eq:p.val (.inr 0) with
  | inr i=>have e:i=0:=Subsingleton.elim _ _;subst i;rw [eq] at last_;exact (no_apex K last_).elim
  | inl v=>
    rw [eq] at last_
    rcases (apex_old G K.c v).mp last_ with h|h
    · subst v
      apply False.elim (no_short p.val p.property.1 3 (by decide) (room K) (.inr 0) ?_)
      calc (p.val^3) (.inr 0)=p.val (p.val (p.val (.inr 0))):=by simp [pow_succ',Perm.mul_apply]
           _=.inr 0:=by rw [eq,left,entry]
    · exact congrArg Sum.inl h
theorem injective:Function.Injective (extend K):=by
  intro p q hit;apply Subtype.ext;apply Equiv.ext;intro x
  by_cases eq:x=K.c 1
  · subst x;exact (K.unique1 _ (p.property.2 _)).trans (K.unique1 _ (q.property.2 _)).symm
  · have run_:=congrArg (fun z:(graph G K.c).Supported=>z.val (.inl x)) hit
    change CycleSplice.added (k:=0) p.val (K.c 1) (.inl x)=CycleSplice.added q.val (K.c 1) (.inl x) at run_
    rw [CycleSplice.old,CycleSplice.old,if_neg eq,if_neg eq] at run_;exact Sum.inl.inj run_
theorem surjective:Function.Surjective (extend K):=by
  intro q;let x:=K.c 1;let y:=K.c 2
  obtain ⟨f,spans,at_,same⟩:=CycleSplice.contract_spanning (k:=0) q.val q.property.1 x y (enters K q)
    (fun i=>Fin.elim0 i) (exits K q)
  have ok:MatchingPermutation.Allowed G.src G.dst f:=by
    intro v;by_cases eq:v=x
    · subst v;rw [at_];exact K.second_
    · have e:=q.property.2 (.inl v)
      rw [←same,CycleSplice.old,if_neg eq] at e
      exact (old_old G K.c _ _).mp e
  exact ⟨⟨f,spans,ok⟩,Subtype.ext same⟩
def cycles:G.Supported≃(graph G K.c).Supported:=
  Equiv.ofBijective (extend K) ⟨injective K,surjective K⟩
end Paper7.DegreeThreeHamiltonian.Regular.Fan
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Fan.cycles
