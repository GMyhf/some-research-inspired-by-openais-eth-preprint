import Paper7.NormalBarrierTracePhysicalAllSlices
import Paper7.NormalBarrierSparseWalsh

/-! The two physical counters enumerate every element of the constructed
field through its coefficient basis. Thus the actual slice sums and the
retained voting word agree with the trace proof, in exactly this order. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Voting.FieldOrder
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape RankReduction.Physical.Walsh
open TraceSlices
open CircuitLanguages CircuitEncoding
def predicate (p:Problem) (x:X p.w):Bool:=p.C.eval (fun i=>bit (x i))
abbrev K (p:Problem):=AdjoinRoot (divisor p.m)
local instance finite (p:Problem):Fintype (K p):=Fintype.ofEquiv (X (k p)) (chart p.m).toEquiv
theorem card (p:Problem):Fintype.card (K p)=Q p:=(Fintype.card_congr (chart p.m).toEquiv).symm.trans (card_cube _)
def element (p:Problem) (j:ℕ):K p:=chart p.m (character (k p) j)
def ordering (p:Problem):Fin (Fintype.card (K p))≃K p:=
  (finCongr (card p)).trans ((enumerate (k p)).trans (chart p.m).toEquiv)
theorem numbered (p:Problem) (i:Fin (Fintype.card (K p))):ordering p i=element p i.val:=rfl

theorem physical_point (p:Problem) [Fact (Irreducible (divisor p.m))] (j i:ℕ):
    Slice.sample (slice_ p j) i=predicate p (TraceSlices.probe (K p) (element p j) (element p i)):=by
  apply congrArg p.C.eval;funext u
  change bitAt p.m (ModulusScan.digits (k p) i) (ModulusScan.digits (k p) j) u.val=_
  unfold bitAt;apply congrArg bit
  change Algebra.trace F (K p) (decode p.m (ModulusScan.digits (k p) i)*decode p.m (ModulusScan.digits (k p) j)^u.val)=_
  have dec (a:ℕ):decode p.m (ModulusScan.digits (k p) a)=element p a:=by
    rw [←chart_word,ModulusScan.digits];apply congrArg (chart p.m);funext t;exact entry_packed ..
  rw [dec,dec];rfl

theorem on_range {α:Type} {l m:ℕ} (f:ℕ→α) (g:Fin m→α) (eq:l=m) (same:∀i:Fin m,f i.val=g i):
    (List.range l).map f=List.ofFn g:=by
  subst l;apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact same ⟨i,by simpa only [List.length_ofFn] using hj⟩
theorem counted (p:Slice.Context) (n:ℕ):
    Slice.count p n=((List.range n).map (Slice.sample p)).foldl Stream.bump 0:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Slice.count,ih,List.range_succ,List.map_append,List.foldl_append];cases h:Slice.sample p n <;>simp [Stream.bump,h]
theorem positive (p:Slice.Context) (n:ℕ):0<Slice.count p n ↔ ∃i<n,Slice.sample p i=true:=by
  induction n with
  | zero=>simp [Slice.count]
  | succ n ih=>
    rw [Slice.count];cases h:Slice.sample p n with
    | false=>
      simp only [Bool.false_eq_true,if_false];rw [ih]
      constructor
      · rintro ⟨i,lt,e⟩;exact ⟨i,by omega,e⟩
      · rintro ⟨i,lt,e⟩;by_cases eq:i=n
        · exact False.elim (Bool.noConfusion ((eq ▸ e).symm.trans h))
        · exact ⟨i,by omega,e⟩
    | true=>simp only [if_true];exact ⟨fun _=>⟨n,by omega,h⟩,fun _=>Nat.zero_lt_succ _⟩
theorem slice_count (p:Problem) [Fact (Irreducible (divisor p.m))] (j:ℕ):
    values p j=TraceSlices.read (K p) (ordering p) (predicate p) (element p j):=by
  change Slice.count (slice_ p j) (Q p)=_
  rw [counted,TraceSlices.read,Stream.run_eq]
  apply congrArg (fun l:List Bool=>l.foldl Stream.bump 0)
  exact on_range _ _ (card p).symm (fun i=>(numbered p i).symm ▸ physical_point p j i.val)
theorem candidate (p:Problem) [Fact (Irreducible (divisor p.m))]:
    (last_ p).candidate=TraceSlices.voted (K p) (ordering p) (predicate p):=by
  have res:=congrArg Prod.fst (prefix_score (values p) (Q p) (Q p) (limited p))
  change (last_ p).candidate=(((List.range (Q p)).map (values p)).foldl Stream.next (0,0)).1 at res
  apply res.trans;rw [TraceSlices.voted,Stream.run_eq]
  apply congrArg (fun l:List ℕ=>(l.foldl Stream.next (0,0)).1)
  exact on_range _ _ (card p).symm (fun i=>(numbered p i).symm ▸ slice_count p i.val)
end Paper7.NormalBarrier.BinaryModulus.Physical.Voting.FieldOrder
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.FieldOrder.candidate

