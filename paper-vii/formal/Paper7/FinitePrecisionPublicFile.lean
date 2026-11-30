import Paper7.FinitePrecisionIndexedCNF

/-! Declared-variable files, preserving every model and every independent
formal literal weight. The supplied public numbering is an argument. -/

namespace Paper7.PublicFile

open BitStream IndexedCNF DefinitionalCNF
open scoped BigOperators Classical

variable {V:Type} {n:ℕ}

def instanceOf (e:V≃Fin n) (F:CNF V) : (k:ℕ)×CNF (Fin k) :=⟨n,rename e F⟩

def encode (e:V≃Fin n) (F:CNF V) : Tape := finiteFile.bits (instanceOf e F)

theorem parse (e:V≃Fin n) (F:CNF V) : finiteFile.parse (encode e F)=some (instanceOf e F,[]) :=
  finiteFile.parse_bits _

theorem correct_size (e:V≃Fin n) (F:CNF V) (h:∀c∈F,c.length≤3) :
    (encode e F).length≤2*addressWidth (n+1)+2+(3*addressWidth n+8)*F.length := by
  rw [encode,finiteFile.bit_length]
  have hr:∀c∈rename e F,c.length≤3:=by
    intro c hc; obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc;simpa using h d hd
  have ht:=file_price n (rename e F) hr
  simpa only [instanceOf,CNFRenumber.clauses] using ht

theorem weighted [Fintype V] {R:Type*} [CommSemiring R] (e:V≃Fin n) (F:CNF V) (U:V→Bool→R) :
    (∑y:{y:Fin n→Bool // Holds (instanceOf e F).2 y},∏j,U (e.symm j) (y.val j))=
      ∑x:{x:V→Bool // Holds F x},∏i,U i (x.val i) := by
  convert CNFRenumber.weighted F e U using 1
  apply Finset.sum_congr
  · ext y; simp
  · intro y _; rfl

theorem simple_bound {m n q S:ℕ} (hm:m≤S) (hn:n≤S) (hq:q≤S) :
    bound m n q≤16*(S+1)*(addressWidth (S+1)+1) := by
  have hi:=bound_mono hm hn hq
  apply hi.trans
  unfold bound
  rw [max_self]
  have hw:=width_mono (Nat.le_succ S)
  have hp:=Nat.mul_le_mul_right S (Nat.add_le_add_right (Nat.mul_le_mul_left 3
    (Nat.add_le_add_right hw 1)) 8)
  nlinarith

#print axioms correct_size
#print axioms weighted
#print axioms simple_bound

end Paper7.PublicFile
