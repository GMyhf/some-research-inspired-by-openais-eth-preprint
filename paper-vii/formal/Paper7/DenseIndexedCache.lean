import Paper7.DenseIndexedScan
import Paper7.DenseMarginalGraphData

/-! Direct-access word execution. The source cursor reads the dense rows in
radix order. Every port builds one shared table of all its marginal
labels, addressed by the digit at that port. Expanded arrays are stored
before their consumers address them. -/
noncomputable section
namespace Paper7.DenseIndexed
open DenseMarginalFile ProductContraction FinitePrecision
open scoped BigOperators

structure Paid (α : Type) where
  val : α
  ops : ℕ

def sweep {α β : Type} (step : α → β → Paid α) (rows : List β) (start : Paid α) : Paid α :=
  rows.foldl (fun s k=>let u:=step s.val k; ⟨u.val,s.ops+u.ops⟩) start

theorem sweep_val {α β : Type} (step : α → β → Paid α) (rows : List β) (s : Paid α) :
    (sweep step rows s).val=rows.foldl (fun t k=>(step t k).val) s.val := by
  induction rows generalizing s with
  | nil=>rfl
  | cons k ks ih=>exact ih _

theorem sweep_cost {α β : Type} (step : α → β → Paid α) (cost : β→ℕ)
    (h : ∀ t k,(step t k).ops=cost k) (rows : List β) (s : Paid α) :
    (sweep step rows s).ops=s.ops+(rows.map cost).sum := by
  induction rows generalizing s with
  | nil=>simp [sweep]
  | cons k ks ih=>
    change (sweep step ks ⟨_,s.ops+(step s.val k).ops⟩).ops=_
    rw [ih,h];simp [Nat.add_assoc]

def fetch {n : ℕ} {A : Fin n → Type} (j : Fin n) (z : (i : Fin n) × A i) (hit : z.1=j) : A j := hit ▸ z.2
theorem fetched {n : ℕ} {A : Fin n → Type} (j : Fin n) (z : (i : Fin n) × A i) (hit : z.1=j) (a : A j)
    (h : z=⟨j,a⟩) : fetch j z hit=a := by subst z;rfl

def build {n : ℕ} {A : Fin n→Type} (entry : (j : Fin n)→Paid (A j)) : Paid ((j : Fin n)→A j) :=
  let data := List.ofFn (fun j=>(⟨j,(entry j).val⟩ : (j : Fin n)×A j))
  let retrieve := fun (j : Fin n)=>data[j.val]'(by simpa only [data,List.length_ofFn] using j.isLt)
  let same (j : Fin n) : (retrieve j).1=j := by simp [retrieve,data]
  ⟨fun j=>fetch j (retrieve j) (same j), ∑j,((entry j).ops+1)⟩

@[simp] theorem build_val {n : ℕ} {A : Fin n→Type} (e : (j : Fin n)→Paid (A j)) (j : Fin n) :
    (build e).val j=(e j).val := by
  unfold build
  apply fetched
  simp only [List.getElem_ofFn]

def addRows {r : ℕ} {I : Type} (rows : List I) (T : I→Word r) : Paid (Word r) :=
  sweep (fun h k=>⟨h+T k,2⟩) rows ⟨0,1⟩

theorem added {r : ℕ} {I : Type} (rows : List I) (T : I→Word r) :
    (addRows rows T).val=(rows.map T).sum := by
  rw [addRows,sweep_val]
  have h (t : Word r) : rows.foldl (fun y k=>y+T k) t=t+(rows.map T).sum := by
    induction rows generalizing t with
    | nil=>simp
    | cons k ks ih=>rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
  exact (h 0).trans (zero_add _)

theorem add_cost {r : ℕ} {I : Type} (rows : List I) (T : I→Word r) : (addRows rows T).ops=1+rows.length*2 := by
  unfold addRows;rw [sweep_cost _ (fun _=>2) (by intros;rfl)];simp

def portScan {q d r : ℕ} (T : Fin (q^d)→Word r) (i : Fin d) : Paid (Fin q→Word r) :=
  sweep (fun h c=>⟨push T i h c,4⟩) (cells q d i) ⟨fun _=>0,q⟩

theorem port_scan {q d r : ℕ} (T : Fin (q^d)→Word r) (i : Fin d) :
    (portScan T i).val=hist T i := sweep_val .. 
theorem port_cost {q d r : ℕ} (T : Fin (q^d)→Word r) (i : Fin d) :
    (portScan T i).ops=q+q^d*4 := by
  unfold portScan;rw [sweep_cost _ (fun _=>4) (by intros;rfl)];simp [width_q]

variable {e q r : ℕ} (S : Side e q r)
def source_ (v : Fin S.vertices) (j : Fin (q^S.arity v)) : Word r := S.value v (finFunctionFinEquiv.symm j)
def cached (v : Fin S.vertices) : Paid (Word r × ((i : Fin (S.arity v))→Fin q→Word r)) :=
  let T:=source_ S v
  let t:=addRows (List.finRange (q^S.arity v)) T
  let m:=build (fun i=>portScan T i)
  ⟨(t.val,m.val),t.ops+m.ops⟩
def sideCache := build (cached S)
def tau (v : Fin S.vertices) := ((sideCache S).val v).1
def portWord (j : Fin e) (a : Fin q) := ((sideCache S).val (S.owner j)).2 (S.port j).2 a

theorem cached_total (v : Fin S.vertices) : tau S v=((total (S.tables v) : ℤ) : Word r) := by
  rw [S.total_eq,tau,sideCache,build_val]
  change (addRows _ _).val=_
  rw [added,← List.ofFn_eq_map,Fin.sum_ofFn]
  simp only [total,Int.cast_sum,source_]
  exact finFunctionFinEquiv.symm.sum_comp (fun t : Fin (S.arity v)→Fin q=>(S.value v t : Word r))

theorem cached_marginal (j : Fin e) (a : Fin q) : portWord S j a=((portMarginal S.owner S.tables j a : ℤ) : Word r) := by
  rw [S.marginal_eq,portWord,sideCache,build_val]
  change (build (A:=fun _ : Fin (S.arity (S.owner j))=>Fin q→Word r) (fun i=>portScan (source_ S (S.owner j)) i)).val (S.port j).2 a=_
  rw [build_val,port_scan]
  rw [show source_ S (S.owner j)=(fun z=>(S.value (S.owner j) z : Word r)) ∘ finFunctionFinEquiv.symm by rfl,correct]
  simp only [marginal,Int.cast_sum,apply_ite,Int.cast_zero]

theorem cache_cost (v : Fin S.vertices) :
    (cached S v).ops=(1+q^S.arity v*2)+S.arity v*(q+q^S.arity v*4+1) := by
  change (addRows _ _).ops+(∑i : Fin (S.arity v),((portScan _ i).ops+1))=_
  simp only [add_cost,port_cost,List.length_finRange,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  
end Paper7.DenseIndexed
#print axioms Paper7.DenseIndexed.cached_total
#print axioms Paper7.DenseIndexed.cached_marginal
#print axioms Paper7.DenseIndexed.cache_cost
