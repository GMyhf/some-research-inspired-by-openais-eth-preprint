import Paper7.NormalBarrierSparseWalshCITapeProjectionMass
import Paper7.NormalBarrierSparseWalshCITapeTrialEntries

/-! Residuals of all trial models are kept distinct by the seed label.
The extra outer label never becomes a hash: every model coefficient is
projected to all of the inner test seeds, masks and true hash bins. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ScoringRows
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ModelProjection
open scoped Classical BigOperators
set_option maxRecDepth 8000

abbrev Coord (p:Origin) (t:ℕ):=Fin (seeds p t)×Loc p t
def coord {p:Origin} {t:ℕ} (a:Coord p t):=Files.pair (cell (seeds p t) a.1.val) (locKey a.2)
def width (p:Origin) (t:ℕ):=2*seeds p t+keyWidth p t+1
def code (p:Origin) (t:ℕ):KeyedSums.Code (Coord p t):=⟨coord,width p t,by
  intro i;simp only [coord,NativeDfsLeaf.Product.pair_size,cell_size,locKey,addr,key_size,width],by
  rintro ⟨s,a⟩ ⟨j,b⟩ h;have e:=PermissionBridgeOrdinary.pair_injective h
  exact Prod.ext (cell_injective _ _ _ e.1) (loc_injective p t e.2)⟩
def tag {I J:Type} (i:I) (v:J×ℤ):(I×J)×ℤ:=((i,v.1),v.2)
def copy {A:Type} (d:ℕ) (r:A×ℤ):=List.ofFn (fun j:Fin d=>tag j r)
def ground {t:ℕ} (b:VectorRows.Bank t):List (Coord b.p t×ℤ):=b.order.flatMap (fun a=>copy (seeds b.p t) (a,b.val a))
def jobs {p:Origin} (t:ℕ) (xs:List (TrialRows.Key p t×ℤ)):List (Coord p t×ℤ):=
  xs.flatMap (fun e=>(moves t (e.1.2,e.2)).map (tag e.1.1))
def selected {p:Origin} {t:ℕ} (s:Fin (seeds p t)):List (TrialRows.Key p t×ℤ)→Entries p
  | []=>[]
  | a::xs=>if a.1.1=s then (a.1.2,a.2)::selected s xs else selected s xs
theorem tag_sum {I J:Type} [DecidableEq I] [DecidableEq J] (s j:I) (i:J) (xs:List (J×ℤ)):
    KeyedSums.sum_ (s,i) (xs.map (tag j))=(if j=s then KeyedSums.sum_ i xs else 0) := by
  by_cases eq_:j=s
  · subst j;simp [KeyedSums.sum_,tag,Function.comp_def]
  · simp [KeyedSums.sum_,tag,Function.comp_def,eq_]
theorem copies {J:Type} [DecidableEq J] (s:Fin d) (j:J) (a:J×ℤ):
    KeyedSums.sum_ (s,j) (copy d a)=(if a.1=j then a.2 else 0) := by
  simp only [KeyedSums.sum_,copy,List.map_ofFn,Function.comp_def,List.sum_ofFn,tag,Prod.mk.injEq,ite_and,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem copied {t:ℕ} (b:VectorRows.Bank t) (s:Fin (seeds b.p t)) (a:Loc b.p t):
    KeyedSums.sum_ (s,a) (ground b)=b.val a := by
  rw [ground,TrialRows.block_sum]
  trans (b.order.map (fun i=>if i=a then b.val i else 0)).sum
  · apply congrArg List.sum;apply List.map_congr_left;intro i _;exact copies s a (i,b.val i)
  · rw [←List.sum_toFinset _ b.unique,VectorRows.complete]
    refine (Finset.sum_eq_single a (fun i _ ne=>if_neg ne) (fun h=>(h (Finset.mem_univ _)).elim)).trans (if_pos rfl)
theorem reading {p:Origin} {t:ℕ} (s:Fin (seeds p t)) (x:X p.v) (xs:List (TrialRows.Key p t×ℤ)):
    read (selected s xs) x=KeyedSums.sum_ (s,x) xs := by
  induction xs with
  | nil=>rfl
  | cons e xs ih=>
    rcases e with ⟨⟨j,y⟩,z⟩
    by_cases eq_:j=s
    · subst j;rw [selected,if_pos rfl]
      simp only [ModelProjection.read,KeyedSums.sum_,List.map_cons,List.sum_cons,Prod.mk.injEq,true_and] at ih ⊢
      exact congrArg ((if y=x then z else 0)+·) ih
    · simpa [selected,eq_,ModelProjection.read,KeyedSums.sum_] using ih
theorem charged {p:Origin} {t:ℕ} (s:Fin (seeds p t)) (a:Loc p t) (xs:List (TrialRows.Key p t×ℤ)):
    KeyedSums.sum_ (s,a) (jobs t xs)= -census (read (selected s xs)) a := by
  rw [←balance (p:=p) t a (selected s xs)]
  induction xs with
  | nil=>rfl
  | cons e xs ih=>
    rcases e with ⟨⟨j,x⟩,z⟩
    change KeyedSums.sum_ (s,a) ((moves t (x,z)).map (tag j)++jobs t xs)=_
    rw [sum_append,tag_sum]
    by_cases same:j=s
    · subst j;rw [selected,if_pos rfl,if_pos rfl,List.flatMap_cons,sum_append,ih]
    · rw [selected,if_neg same,if_neg same,zero_add];exact ih
def transactions {t:ℕ} (b:VectorRows.Bank t) (xs:List (TrialRows.Key b.p t×ℤ)):=ground b++jobs t xs
theorem value {t:ℕ} (b:VectorRows.Bank t) (xs:List (TrialRows.Key b.p t×ℤ)) (s:Fin (seeds b.p t)) (a:Loc b.p t):
    KeyedSums.sum_ (s,a) (transactions b xs)=b.val a-census (read (selected s xs)) a :=
  (sum_append _ _ _).trans ((congrArg₂ (·+·) (copied b s a) (charged s a xs)).trans (sub_eq_add_neg ..).symm)
theorem full {t:ℕ} (b:VectorRows.Bank t) (xs:List (TrialRows.Key b.p t×ℤ)) (i:Coord b.p t):
    i∈KeyedSums.keys (code b.p t) (transactions b xs) := by
  apply (KeyedSums.occurs ..).2;apply List.mem_map.mpr
  refine ⟨(i,b.val i.2),List.mem_append_left _ (List.mem_flatMap.mpr ⟨i.2,b.full i.2,List.mem_ofFn.mpr ⟨i.1,?_⟩⟩),rfl⟩
  rfl

end Paper7.NormalBarrier.SparseWalshCI.ScoringRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.ScoringRows.value

