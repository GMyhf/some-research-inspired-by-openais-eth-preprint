import Paper7.FourCloneMomentAtom
import Paper7.FourCloneMomentGraphLabels

/-! All single-coordinate probabilities are calculated on the actual
graph-indexed independent tape, using the shared exterior key and one
private-code block per pin. All nonpin subdivisions use a fresh
ordinary head symbol. -/
noncomputable section
namespace Paper7.FourCloneMoment.Label
open Symbols MainAverage LocalLaw CNF
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K)
def second {A B:Type}:Lens (A×B) B where
  get:=Prod.snd
  put p x:=(p.1,x)
  get_put _ _:=rfl
  put_get _:=rfl
  put_put _ _ _:=rfl
def headLens (j:Key G K):Lens (Key G K→Head) S:=(Lens.key j).comp Lens.first
def privateLens (v:V):Lens (Key G K→Head) Dice.Outcomes:=
  (two (Sum.inr (Sum.inr (key v)):Key G K) (.inr (.inl v)) (by intro h;cases h)).comp (Lens.first.prod second)
theorem dice_law (v:V) (f:Dice.Outcomes→ℚ):mean (fun H:Key G K→Head=>f (dice G key H v))=mean f:=
  lens (privateLens G key v) f
theorem seen_symbol (s:S):mean (fun z:Dice.Outcomes=>indicator (Dice.seen z=s))=1/64:=by
  rw [Dice.joint (fun _ r _=>indicator (r=s))]
  have sum_ (a:S): (∑r,∑b,atom a r b*indicator (r=s))=∑b,atom a s b:=by
    rw [Finset.sum_eq_single s]
    · simp [indicator]
    · intro r _ ne;simp [indicator,ne]
    · simp
  simp_rw [sum_];exact each_symbol.2.1 s
theorem uniform (j:Kind (Site G) V) (c:S):mean (fun H:Key G K→Head=>indicator (sample G key H j=c))=1/64:=by
  have plain(i:Key G K):mean (fun H:Key G K→Head=>indicator ((H i).1=c))=1/64:=by
    calc _=mean (fun r:S=>indicator (r=c)):=lens (headLens G i) _
         _=_:=by norm_num [mean,indicator]
  cases j with
  | plain i=>exact plain (.inl i)
  | exterior v=>exact plain (.inr (.inr (key v)))
  | subdivision v=>exact (dice_law G key v (fun z=>indicator (Dice.seen z=c))).trans (seen_symbol c)
  | privateClone v=>exact (dice_law G key v (fun z=>indicator (Dice.own z=c))).trans (Dice.clone_symbol c)

variable (regular:∀v,GraphCutMoments.degree G v=3)
def headCell (H:Key G K→Head) (e:Wire G):S×S:=
  (sample G key H (role G (.inl e.1)),sample G key H (role G (.inr (owner G regular e))))
omit [Fintype V] [Fintype K] in
theorem column_out (p:Literal G) (u:Column G):
    (Sum.inl (.inl p):Key G K)∉support G key (role G (.inr u)):=by
  rcases u with ⟨v,i⟩|u
  · by_cases hit:i=0 <;>simp [role,support,hit]
  · rcases u with v|u
    · simp [role,support]
    · cases u <;>simp [role,support]
theorem ordinary (p:Literal G) (plain:role G (.inl p)=Kind.plain (.inl p)) (b:Bool) (c:S×S):
    mean (fun H:Key G K→Head=>indicator (headCell G key regular H (p,b)=c))=1/64^2:=by
  let j:=role G (.inr (owner G regular (p,b)))
  let sx:=support G key (.plain (.inl p));let sy:=support G key j
  let row_:=fun H:Key G K→Head=>sample G key H (.plain (.inl p))
  let col_:=fun H:Key G K→Head=>sample G key H j
  have dis:Disjoint sx sy:=by apply Finset.disjoint_singleton_left.mpr;exact column_out G key p _
  have eq_(H:Key G K→Head):indicator (headCell G key regular H (p,b)=c)=indicator (row_ H=c.1)*indicator (col_ H=c.2):=by
    change indicator ((sample G key H (role G (.inl p)),col_ H)=c)=_
    rw [plain];rcases c with ⟨i,j⟩
    by_cases x:row_ H=i <;>by_cases y:col_ H=j <;>simp [indicator,Prod.ext_iff,x,y,row_] at *
  simp_rw [eq_]
  rw [independent sx sy dis (fun H=>indicator (row_ H=c.1)) (fun H=>indicator (col_ H=c.2))]
  · rw [uniform G key (.plain (.inl p)),uniform G key j];norm_num
  · intro w x agree;exact congrArg (fun z=>indicator (z=c.1)) (sample_sees G key _ w x agree)
  · intro w x agree;exact congrArg (fun z=>indicator (z=c.2)) (sample_sees G key _ w x agree)
theorem pin_pair (v:V) (c:S×S):
    mean (fun H:Key G K→Head=>indicator (headCell G key regular H (pin G v,true)=c))+
    mean (fun H:Key G K→Head=>indicator (headCell G key regular H (pin G v,false)=c))=2/64^2:=by
  let f:=fun z:Dice.Outcomes=>indicator (Dice.seen z=c.1 ∧ z.1=c.2)
  let h:=fun z:Dice.Outcomes=>indicator (Dice.seen z=c.1 ∧ Dice.own z=c.2)
  have one(H:Key G K→Head):indicator (headCell G key regular H (pin G v,true)=c)=f (dice G key H v):=by
    simp [indicator,f,headCell,role,sample,CNF.owner,CNF.clauseId,Dice.seen,Prod.ext_iff]
  have other(H:Key G K→Head):indicator (headCell G key regular H (pin G v,false)=c)=h (dice G key H v):=by
    simp [indicator,h,headCell,role,sample,CNF.owner,CNF.cloneId,Dice.seen,Dice.own,Prod.ext_iff]
  simp_rw [one,other];rw [dice_law,dice_law];exact Dice.equal_pair c.1 c.2
end Paper7.FourCloneMoment.Label
#print axioms Paper7.FourCloneMoment.Label.uniform
#print axioms Paper7.FourCloneMoment.Label.ordinary
#print axioms Paper7.FourCloneMoment.Label.pin_pair
