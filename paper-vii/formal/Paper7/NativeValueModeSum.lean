import Paper7.NativeValueModeLayout
import Paper7.NativeValueWeightedPaths

/-! The independent masks of the original first m groups form a single
counted summand. Summing their weights gives the original group prefix
in the common integral order before its coordinate reduction. -/
noncomputable section
namespace Paper7.NativeValueOracle.ModeSum
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
open scoped BigOperators
attribute [local irreducible] PermissionModulusLift.lifted Prints Computes Stage
set_option maxHeartbeats 1700000

variable {α:Type} (job:α→GroupProduct.Job)
abbrev R (a:α):=Integral (job a).z.q.s.scale (job a).z.visit.ell

def select {K:Type} [One K] (h:Prop) [Decidable h] (e:ℕ) (f:(Fin e→Bool)→K) (x:Fin (if h then e else 0)→Bool):K:=
  if yes:h then f (fun i=>x (Fin.cast (by rw [if_pos yes]) i)) else 1

theorem sum_select {K:Type} [CommSemiring K] (h:Prop) [Decidable h] (e:ℕ) (f:(Fin e→Bool)→K):
    (∑x:Fin (if h then e else 0)→Bool,select h e f x)=if h then ∑y,f y else 1:=by
  by_cases yes:h
  · have size:(if h then e else 0)=e:=if_pos yes
    let eqv:((Fin (if h then e else 0))→Bool)≃(Fin e→Bool):=(finCongr size).arrowCongr (Equiv.refl _)
    apply Eq.trans _ (if_pos yes).symm
    calc
      _=∑x,f (eqv x):=Finset.sum_congr rfl (fun x _=>by unfold select;rw [dif_pos yes];rfl)
      _= _:=eqv.sum_comp f
  · simp [select,yes]

def factor (a:α) (g:Fin 64) (x:Fin (ModeLayout.width job a g)→Bool):R job a:=
  select (g.val<(job a).limit.val) (ModeLayout.edges job a g) (NativeCount.assignmentWeight (ModeMasks.site job (a,g)).network) x

def domain:WeightedPaths.Domain α where
  source:=GroupProduct.raw job
  s:=fun a=>(job a).z.q.s.scale
  w:=fun a=>(job a).z.w
  ell:=fun a=>(job a).z.visit.ell
  bits:=PackedRows.width (ModeLayout.width job)
  value:=fun a x=>∏g,factor job a g (PackedRows.equivalence (ModeLayout.width job) a x g)

theorem dimensions:WeightedPaths.Dimensions (domain job):=by
  let s:=GroupProduct.raw job;let z:=fun a=> (job a).z
  let t:Prints s (fun a=>(job a).z.file):=(copy s).first.second
  have child:Prints s (fun a=>(job a).base.site.r.source):=(copy s).first.first.both (t.then_ (Ticket.descend.reindex z))
  exact ⟨PackedRows.sum_file _ s (ModeLayout.dimensions job),t.then_ ((Ticket.pointField 7).reindex z),
    child.then_ (Rooted.extension.reindex (fun a=>(job a).base.site.r)),t.then_ ((Ticket.parentField 7).reindex z)⟩

theorem select_mod {K L:Type} [CommSemiring K] [CommSemiring L] (φ:K→+*L) (h:Prop) [Decidable h] (e:ℕ)
    (f:(Fin e→Bool)→K) (x:Fin (if h then e else 0)→Bool):
    (if h then φ (f (fun i:Fin e=>if yes:h then x (Fin.cast (by rw [if_pos yes]) i) else false)) else 1)=
      φ (select h e f x):=by
  by_cases yes:h <;>simp [select,yes]

def assigned (a:α) (x:PackedRows.Row (ModeLayout.width job) a):ModeMasks.Masks job a:=
  fun g=>ModeLayout.row job a g (PackedRows.equivalence (ModeLayout.width job) a x g)

theorem factor_reduced (a:α) (x:PackedRows.Row (ModeLayout.width job) a) (g:Fin 64):
    ModeMasks.select job ⟨a,assigned job a x⟩ g=WeightedPaths.reduced (domain job) a
      (factor job a g (PackedRows.equivalence (ModeLayout.width job) a x g)):=by
  unfold ModeMasks.select ModeMasks.term assigned ModeLayout.row factor
  dsimp only
  exact select_mod (WeightedPaths.reduced (domain job) a) (g.val<(job a).limit.val) _ _ _

theorem spelling (v:ModeLayout.Work job): (ModeMasks.bank job (ModeLayout.expand job v)).answer=WeightedPaths.output (domain job) v:=by
  obtain ⟨a,x⟩:=v
  unfold ModeLayout.expand Factors.Bank.answer ModeMasks.bank WeightedPaths.output
  dsimp only
  let j:=job a
  apply congrArg (block j.z.q.s.scale j.z.w j.z.visit.ell)
  change (∏g,ModeMasks.select job ⟨a,assigned job a x⟩ g)=WeightedPaths.reduced (domain job) a
    (∏g,factor job a g (PackedRows.equivalence (ModeLayout.width job) a x g))
  rw [map_prod];exact Finset.prod_congr rfl (fun g _=>factor_reduced job a x g)

theorem weight_file (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site job))):
    Stage O (WeightedPaths.file (domain job)) (WeightedPaths.output (domain job)):=by
  change Stage O (ModeLayout.file job) (WeightedPaths.output (domain job))
  exact (ModeLayout.weights job O std roots).congr (spelling job)

theorem product_prefix {K:Type} [CommMonoid K] (f:Fin 64→K) (m:Fin 65):
    (∏g:Fin 64,if g.val<m.val then f g else 1)=Control.prefixValue f m.val:=by
  have bound:m.val≤64:=by have h:=m.isLt;omega
  let p:=fun g:Fin 64=>g.val<m.val
  let e:Fin m.val≃{g:Fin 64//p g}:=⟨fun i=>⟨Fin.castLE bound i,i.isLt⟩,fun g=>⟨g.val.val,g.property⟩,
    fun _=>rfl,fun _=>rfl⟩
  rw [←Finset.prod_filter,Finset.prod_subtype _ (p:=p) (by intro i;simp [p]),GroupProduct.prefix_product _ _ bound]
  exact (e.prod_comp (fun i=>f i.val)).symm

theorem source_term (a:α) (g:Fin 64):WeightedPaths.reduced (domain job) a
     (∑x:(ModeMasks.site job (a,g)).assignment, NativeCount.assignmentWeight (ModeMasks.site job (a,g)).network x)=(job a).values g:=by
  let z:=ModeMasks.site job (a,g)
  change z.φ (∑x:z.assignment,NativeCount.assignmentWeight z.network x)=z.φ (NativeNetwork.contraction z.network)
  apply congrArg z.φ;unfold NativeNetwork.contraction
  apply Finset.sum_congr
  · ext x;simp only [Finset.mem_univ]
  · intro x _;rfl

theorem single_sum (a:α) (g:Fin 64):WeightedPaths.reduced (domain job) a (∑x,factor job a g x)=
    if g.val<(job a).limit.val then (job a).values g else 1:=by
  let φ:=WeightedPaths.reduced (domain job) a;let v:(Fin (ModeLayout.edges job a g)→Bool)→R job a:=NativeCount.assignmentWeight (ModeMasks.site job (a,g)).network
  let small:=g.val<(job a).limit.val
  have summed:=sum_select (K:=R job a) small (ModeLayout.edges job a g) v
  apply (congrArg φ summed).trans;by_cases h:small
  · simp only [small] at h;change φ (if g.val<(job a).limit.val then ∑x,v x else 1)=_
    rw [if_pos h,if_pos h];exact source_term job a g
  · simp only [small] at h;change φ (if g.val<(job a).limit.val then ∑x,v x else 1)=_
    rw [if_neg h,if_neg h,map_one]

theorem actual (a:α):WeightedPaths.answer (domain job) a=Control.prefixValue (job a).values (job a).limit.val:=by
  let j:=job a;let e:=PackedRows.equivalence (ModeLayout.width job) a;let f:=factor job a;let φ:=WeightedPaths.reduced (domain job) a
  change φ (∑x,∏g,f g (e x g))=_
  rw [e.sum_comp (fun x=>∏g,f g (x g)),←Fintype.prod_sum f,map_prod,←product_prefix]
  exact Finset.prod_congr rfl (fun g _=>single_sum job a g)

end Paper7.NativeValueOracle.ModeSum
#print axioms Paper7.NativeValueOracle.ModeSum.actual
#print axioms Paper7.NativeValueOracle.ModeSum.weight_file
