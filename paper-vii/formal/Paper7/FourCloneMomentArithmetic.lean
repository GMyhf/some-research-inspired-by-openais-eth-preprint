import Paper7.DenseIndexedProducts
import Paper7.FourCloneMomentMomentBudget
import Paper7.FourCloneMomentDegree

/-! Finite public scans in the original indexed word representation.
These are actual arithmetic traversals; every accumulated addition,
multiplication and every supplied local operand is charged. -/
noncomputable section
namespace Paper7.FourCloneMoment.Arithmetic
open DenseIndexed FinitePrecision
open scoped Classical BigOperators
variable {p:ℕ} {I:Type}
def sum_ (rows:List I) (read:I→Paid (Word p)):Paid (Word p):=
  sweep (fun h i=>let z:=read i;⟨h+z.val,z.ops+1⟩) rows ⟨0,1⟩
theorem sum_val (rows:List I) (read:I→Paid (Word p)):(sum_ rows read).val=(rows.map (fun i=>(read i).val)).sum:=by
  rw [sum_,sweep_val]
  have go (xs:List I) (v:Word p):xs.foldl (fun a i=>a+(read i).val) v=v+(xs.map (fun i=>(read i).val)).sum:=by
    induction xs generalizing v with
    | nil=>simp
    | cons i is ih=>simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
  exact (go rows 0).trans (zero_add _)
theorem sum_cost (rows:List I) (read:I→Paid (Word p)):(sum_ rows read).ops=1+(rows.map (fun i=>(read i).ops+1)).sum:=by
  exact sweep_cost (fun h i=>let z:=read i;⟨h+z.val,z.ops+1⟩) (fun i=>(read i).ops+1) (fun _ _=>rfl) rows ⟨0,1⟩
def fold (mul_:Bool) (s:Finset I) (read:I→Paid (Word p)):Paid (Word p):=if mul_ then prod_ s.toList read else sum_ s.toList read
theorem val_sum (s:Finset I) (read:I→Paid (Word p)):(fold false s read).val=∑i∈s,(read i).val:=by
  rw [fold,if_neg (by decide),sum_val,Finset.sum_map_toList]
theorem val_prod (s:Finset I) (read:I→Paid (Word p)):(fold true s read).val=∏i∈s,(read i).val:=by
  rw [fold,if_pos (by decide),prod_val,Finset.prod_map_toList]
theorem cost (m:Bool) (s:Finset I) (read:I→Paid (Word p)) (bound:ℕ) (fits:∀i,(read i).ops≤bound):
    (fold m s read).ops≤1+s.card*(bound+1):=by
  have raw:(s.toList.map (fun i=>(read i).ops+1)).sum≤s.card*(bound+1):=by
    rw [Finset.sum_map_toList]
    calc _≤∑_i∈s,(bound+1):=Finset.sum_le_sum (fun i _=>Nat.succ_le_succ (fits i))
         _=_:=by simp
  cases m <;>simp only [fold,Bool.false_eq_true,if_false,if_true,prod_cost,sum_cost] <;>omega
def multiply (a b:Paid (Word p)):Paid (Word p):=⟨a.val*b.val,a.ops+b.ops+1⟩
def load (x:Word p):Paid (Word p):=⟨x,1⟩
end Paper7.FourCloneMoment.Arithmetic
namespace Paper7.FourCloneMoment.CNF
open FinitePrecision NativeNetwork NativePackets Arithmetic DenseIndexed
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
variable {R:Type} [CommRing R] (σ:V→Bool) {a B r:ℕ} (F:Packing (network G regular R σ) a B)
    (O:Ownership F 0 r) (g:Fin r)
theorem real_arity (v:Column G):Fintype.card (OldColumns.Port (N:=network G regular R σ) v)≤12:=by
  let to_:OldColumns.Port (N:=network G regular R σ) v→incidence G (.inr v):=fun e=>⟨e.val,by
    have occurred:=(incident G regular e.val).2
    change e.val∈incidence G (.inr (owner G regular e.val)) at occurred
    have same:owner G regular e.val=v:=e.property
    rwa [same] at occurred⟩
  have inj:Function.Injective to_:=fun _ _ eq_=>Subtype.ext (congrArg (fun e:incidence G (.inr v)=>e.val) eq_)
  exact (Fintype.card_le_of_injective _ inj).trans ((Fintype.card_coe _).le.trans (degree_bound G regular (.inr v)))
theorem truth_entries (v:Column G):Fintype.card (OldColumns.Port (N:=network G regular R σ) v→Bool)≤4096:=by
  rw [Fintype.card_fun,Fintype.card_bool];exact Nat.pow_le_pow_right (by decide) (real_arity (R:=R) G regular σ v)
def localCode (p:ℕ) (v:OldColumns.Old F O g) (x:OldColumns.Port v.val→Bool):Paid (Word p):=
  let input:Word p:=(colAccept G regular σ v.val (OldColumns.extend (N:=network G regular R σ) v.val x)).toNat
  multiply (load input) (fold true Finset.univ (fun e:OldColumns.Port v.val=>load
    ((if selectedCol G regular σ F O g v e ∧ x e=true then 1+(Kernel.binomial a).natAbs else 1:ℕ):Word p)))
theorem local_value (p:ℕ) (v:OldColumns.Old F O g) (x:OldColumns.Port v.val→Bool):
    (localCode G regular σ F O g p v x).val=(natWeight G regular σ F O g v x:Word p):=by
  unfold localCode natWeight multiply load;rw [val_prod,Nat.cast_mul,Nat.cast_prod]
theorem local_visits (p:ℕ) (v:OldColumns.Old F O g) (x:OldColumns.Port v.val→Bool):
    (localCode G regular σ F O g p v x).ops≤27:=by
  have h:=cost true (Finset.univ:Finset (OldColumns.Port v.val)) (fun e:OldColumns.Port v.val=>load
    ((if selectedCol G regular σ F O g v e ∧ x e=true then 1+(Kernel.binomial a).natAbs else 1:ℕ):Word p)) 1 (fun _=>le_rfl)
  simp only [Finset.card_univ] at h
  change 1+(fold true Finset.univ (fun e:OldColumns.Port v.val=>load ((if selectedCol G regular σ F O g v e ∧ x e=true then 1+(Kernel.binomial a).natAbs else 1:ℕ):Word p))).ops+1≤_
  have limited:=real_arity (R:=R) G regular σ v.val;omega
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.local_visits
