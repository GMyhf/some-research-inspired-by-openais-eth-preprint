import Paper7.QuadraticVerifierPhysicalWalshBytes
import Paper7.QuadraticVerifierCount

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open scoped BigOperators

def subtotal (w f : Fin r→F) (h : ℕ):F:=∑ i : Fin r,if i.val<h then w i*f i else 0
theorem subtotal_next (w f : Fin r→F) (i : Fin r):
    subtotal w f (i.val+1)=subtotal w f i.val+w i*f i:=by
  have term (j : Fin r):(if j.val < i.val+1 then w j*f j else 0)=
      (if j.val < i.val then w j*f j else 0)+(if i=j then w i*f i else 0):=by
    by_cases same:i=j
    · subst j;simp
    · have ne:i.val≠j.val:=fun h=>same (Fin.ext h)
      by_cases order:j.val < i.val <;>simp [same,order,show j.val < i.val+1 ↔ j.val < i.val by omega]
  simp only [subtotal,term,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]

def portion (qs : Fin r→Poly n) (w : X r) (h : ℕ):Poly n:=
  poly (subtotal w (fun i=>(qs i).c) h) (fun j=>subtotal w (fun i=>(qs i).l j) h)
    (fun i j=>subtotal w (fun b=>(qs b).q i j) h)

theorem total_row (qs : Fin r→Poly n) (w : X r):portion qs w r=weighted qs w:=by simp [portion,weighted,subtotal]

theorem zero_cell (qs : Fin r→Poly n) (w : X r) (j : ℕ) (inside:j<polyCells n):
    Tape.atCell (portion qs w 0) j=false:=by
  rcases addresses n j inside with rfl|⟨i,rfl⟩|⟨⟨i,k⟩,rfl⟩
  · simp [Tape.atCell,portion,subtotal,Tape.bit]
  · rw [lin_cell];simp [portion,subtotal,Tape.bit]
  · rw [Tape.at_quad];simp [portion,subtotal,Tape.bit]

theorem portion_cell (qs : Fin r→Poly n) (w : X r) (i : Fin r) (j : ℕ) (inside:j<polyCells n):
    Tape.atCell (portion qs w (i.val+1)) j=
      Bool.xor (Tape.atCell (portion qs w i.val) j) (Tape.bit (w i) && Tape.atCell (qs i) j):=by
  rcases addresses n j inside with rfl|⟨k,rfl⟩|⟨⟨k,l⟩,rfl⟩
  · change Tape.bit (portion qs w (i.val+1)).c=Bool.xor (Tape.bit (portion qs w i.val).c) (Tape.bit (w i) && Tape.bit (qs i).c)
    simp only [portion,poly_c,subtotal_next,Tape.bit_add,Tape.bit_mul]
  · simp only [lin_cell,portion,poly_l,subtotal_next,Tape.bit_add,Tape.bit_mul]
  · simp only [Tape.at_quad,portion,poly_q,subtotal_next,Tape.bit_add,Tape.bit_mul]

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.portion_cell

