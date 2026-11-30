import Paper7.NativeBinaryPackBit
import Paper7.NativeBinaryBitwise

/-! Initialize an entire word bank from original Boolean input cells and
public zeros, retaining the raw input and all public file cells. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat FinitePrecision

def Ready (bank : ℕ) (source : Option ℕ) := ∀a,source=some a → a<bank

def sourceValue (w : ℕ) (m : ℤ→Bool) : Option ℕ→Word w
  | none=>0
  | some a=>NativeBoolean.bit (m a)

def sourceRows (w bank : ℕ) : Option ℕ→List Row
  | none=>zeroRows w bank
  | some a=>bitRows w a bank

theorem source_old (w bank : ℕ) (o : Option ℕ) (m : ℤ→Bool) (j : ℕ) (hj : j<bank) :
    rows 0 m (sourceRows w bank o) j=m j := by
  cases o with
  | none=>exact map_old w _ _ bank _ m j hj
  | some a=>exact bit_old w a bank m j hj

theorem source_value (w bank : ℕ) (o : Option ℕ) (m : ℤ→Bool) (ready : Ready bank o) :
    view (rows 0 m (sourceRows w bank o)) bank w=encode w (sourceValue w m o) := by
  cases o with
  | none=>exact zero_word w bank m
  | some a=>exact bit_word w a bank m (ready a rfl)

theorem source_preserved (w bank : ℕ) (o : Option ℕ) (m v : ℤ→Bool)
    (ready : Ready bank o) (old : ∀j : ℕ,j<bank → v j=m j) : sourceValue w v o=sourceValue w m o := by
  cases o with
  | none=>rfl
  | some a=>exact congrArg NativeBoolean.bit (old a (ready a rfl))

def initializeRows (w : ℕ) : List (Option ℕ)→ℕ→List Row
  | [],_=>[]
  | o::os,bank=>sourceRows w bank o++initializeRows w os (bank+w)

theorem initialize_old (w : ℕ) (os : List (Option ℕ)) (bank : ℕ) (m : ℤ→Bool) (j : ℕ) (hj : j<bank) :
    rows 0 m (initializeRows w os bank) j=m j := by
  induction os generalizing bank m with
  | nil=>rfl
  | cons o os ih=>
    rw [initializeRows,rows_append,ih (bank+w) _ (by omega)]
    exact source_old w bank o m j hj

theorem initialize_value (w : ℕ) (os : List (Option ℕ)) (bank : ℕ) (m : ℤ→Bool)
    (ready : ∀o∈os,Ready bank o) :
    ∀i : Fin os.length,view (rows 0 m (initializeRows w os bank)) (bank+i.val*w) w=encode w (sourceValue w m (os.get i)) := by
  induction os generalizing bank m with
  | nil=>intro i;exact Fin.elim0 i
  | cons o os ih=>
    intro i
    let v:=rows 0 m (sourceRows w bank o)
    have old (j : ℕ) (hj : j<bank) : v j=m j:=source_old w bank o m j hj
    have tail_ready (x : Option ℕ) (hx : x∈os) : Ready (bank+w) x:=by
      intro a ha
      exact (ready x (List.mem_cons_of_mem _ hx) a ha).trans_le (Nat.le_add_right bank w)
    rw [initializeRows,rows_append]
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero,List.get_eq_getElem,List.getElem_cons_zero]
      apply (below_view v (rows 0 v (initializeRows w os (bank+w))) (bank+w) bank w
        (fun j hj=>initialize_old w os (bank+w) v j hj) le_rfl).trans
      exact source_value w bank o m (ready o List.mem_cons_self)
    · have later:=ih (bank+w) v tail_ready j
      have same : sourceValue w v (os.get j)=sourceValue w m (os.get j):=
        source_preserved w bank (os.get j) m v (ready _ (List.mem_cons_of_mem _ (List.get_mem ..))) old
      rw [same] at later
      simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,
        show bank+(j.val+1)*w=(bank+w)+j.val*w by ring] using later

#print axioms initialize_value
end Paper7.NativeBinary
