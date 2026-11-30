import Paper7.AlgebraPermissionExposedDoubleGuard
import Paper7.AlgebraPermissionExposedBatchWire

/-! Each nonadaptive request has two independently decodable fields:
the actual augmented signed formula and the chosen native layout file. -/
namespace Paper7.PermissionExposedDoubleWire
open DefinitionalCNF PermissionDiagonalOrder PermissionExposedSheetBudget PermissionExposedQueryBatch
  PermissionExposedScheduledSigned PermissionExposedPairStream PermissionExposedQueryWire PermissionExposedDoubleAt
  PermissionTransferTables WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped Classical
attribute [local instance] Classical.propDecidable

abbrev Request:=List Bool×List Bool
noncomputable def request {q:ℕ} (F:CNF (Fin q)) (h j:ℕ) (P:Family 7) (s n:Term 7):Request:=
  let b:=point h j
  (sheet F b.1 b.2.1 b.2.2,PermissionExposedHostData.file F b.1 b.2.1 b.2.2 P s n)
noncomputable def requests {q:ℕ} (F:CNF (Fin q)) (h:ℕ) (P:Family 7) (s n:Term 7):List Request:=
  if h=0 then [] else if []∈F then [] else (List.range (nrow h)).map (fun j=>request F h j P s n)
def wire (r:Request):=word r.1++word r.2
def parse (bits:List Bool):Option (Request×List Bool):=do
  let a←read bits;let b←read a.2;return ((a.1,b.1),b.2)
theorem parse_wire (r:Request) (rest:List Bool):parse (wire r++rest)=some (r,rest):=by
  rw [parse,wire,List.append_assoc,decoded]
  change (do let b←read (word r.2++rest);return ((r.1,b.1),b.2))=_
  rw [decoded];rfl
def pieces (r:Request) (k u:ℕ):=frame r.1 k++frame r.2 u
def pairs (xs:List Request) (k u:ℕ):=xs.flatMap fun r=>pieces r k u
def width_ (k u:ℕ):=(3*k+1)+(3*u+1)
def count (n:Term 7) (A:ℕ):=nrow A*width_ (bytes A) (PermissionExposedHostBudget.upper n A)
def extent (n:Term 7) (A:ℕ):=nrow A*PermissionExposedDoubleFrame.cells n A
theorem twice (n:Term 7) (A:ℕ):2*count n A=extent n A:=by
  unfold count extent width_ PermissionExposedDoubleFrame.cells span;ring

theorem number {q:ℕ} (F:CNF (Fin q)) (h:ℕ) (P:Family 7) (s n:Term 7):
    (requests F h P s n).length=if h=0 ∨ []∈F then 0 else nrow h:=by
  by_cases e:h=0 <;> by_cases z:[]∈F <;> simp [requests,e,z]
theorem fit {q:ℕ} (F:CNF (Fin q)) (h A:ℕ) (P:Family 7) (s n:Term 7)
    (nv:q≤A) (nr:F.length≤A) (nh:total F≤A) (hh:h≤A):
    ∀r∈requests F h P s n,r.1.length≤bytes A ∧ r.2.length≤PermissionExposedHostBudget.upper n A:=by
  unfold requests;split
  · simp
  · split
    · simp
    · intro r hr
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
      have js:=List.mem_range.mp hj
      let u:=axes h ⟨j,js⟩
      have xx:= (Nat.le_of_lt_succ u.1.isLt).trans hh
      have yy:= (Nat.le_of_lt_succ u.2.1.isLt).trans hh
      have zz:= (Nat.le_of_lt_succ u.2.2.isLt).trans hh
      rw [request,point,dif_pos js]
      refine ⟨PermissionExposedSheetBudget.fits F A _ _ _ nv nr nh xx yy zz,?_⟩
      have b:=PermissionExposedHostBudget.bound F A u.1.val u.2.1.val u.2.2.val n nv nr nh xx yy zz
      exact (NativeBinary.view_length ..).le.trans (b.1.trans b.2)

theorem pair_count (xs:List Request) (k u:ℕ):(pairs xs k u).length=xs.length*width_ k u:=by
  induction xs with
  | nil=>simp only [pairs,List.flatMap_nil,List.length_nil,Nat.zero_mul]
  | cons r tail ih=>
    change ((frame r.1 k++frame r.2 u)++pairs tail k u).length=(tail.length+1)*width_ k u
    rw [List.length_append,List.length_append,frame_length,frame_length,ih,Nat.add_mul tail.length 1,Nat.one_mul]
    exact Nat.add_comm ..

theorem main_raw {q:ℕ} (F:CNF (Fin q)) (h A:ℕ) (P:Family 7) (s n:Term 7):
    raw (pairs (requests F h P s n) (bytes A) (PermissionExposedHostBudget.upper n A))=
      PermissionExposedDoubleGuard.content F P s n A h:=by
  rw [requests,PermissionExposedDoubleGuard.content]
  by_cases z:h=0
  · rw [if_pos z,if_pos z];rfl
  rw [if_neg z,if_neg z]
  by_cases e:[]∈F
  · rw [if_pos e,if_pos e];rfl
  rw [if_neg e,if_neg e]
  simp only [pairs,List.flatMap_map,raw,List.flatMap_assoc]
  apply List.flatMap_congr;intro j _
  let b:=point h j;let k:=bytes A;let u:=PermissionExposedHostBudget.upper n A
  let r:=request F h j P s n
  change raw (frame r.1 k++frame r.2 u)=_
  rw [show raw (frame r.1 k++frame r.2 u)=raw (frame r.1 k)++raw (frame r.2 u) from List.flatMap_append,
    raw_frame,raw_frame];rfl

theorem words (xs:List Request) (k u:ℕ) (fit_:∀r∈xs,r.1.length≤k ∧ r.2.length≤u):
    selected (pairs xs k u)=xs.flatMap wire:=by
  have cat (a b:List Pair_):selected (a++b)=selected a++selected b:=List.flatMap_append
  induction xs with
  | nil=>rfl
  | cons r rest ih=>
    change selected ((frame r.1 k++frame r.2 u)++pairs rest k u)=wire r++rest.flatMap wire
    have ok:=fit_ r (List.mem_cons_self ..)
    rw [cat,cat,selected_frame _ _ ok.1,selected_frame _ _ ok.2,ih (fun x hx=>fit_ x (List.mem_cons_of_mem _ hx))]
    rfl

#print axioms main_raw
#print axioms words
end Paper7.PermissionExposedDoubleWire
