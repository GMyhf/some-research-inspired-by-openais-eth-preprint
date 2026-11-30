import SharpFixedCodeNormalization

namespace SharpETH.Fixed.CodeNormalization
open SharpUpper.Canonical

def encodePair {n : ℕ} (lit : Fin n × Bool) : ℕ := 2*lit.1.val + lit.2.toNat

theorem encode_pair_legal {n : ℕ} (l : Fin n × Bool) : encodePair l / 2 < n := by
  obtain ⟨v,b⟩ := l
  have h := v.isLt
  cases b <;> simp only [encodePair,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem decode_encode_pair {n : ℕ} (l : Fin n × Bool) (h : encodePair l / 2 < n) :
    decodeLiteral n (encodePair l) h=l := by
  obtain ⟨v,b⟩ := l
  apply Prod.ext
  · apply Fin.ext
    cases b <;> simp only [decodeLiteral,encodePair,Bool.toNat_false,Bool.toNat_true] <;> omega
  · cases b <;> simp [decodeLiteral,encodePair]

theorem encode_decode_literal (n c : ℕ) (h : c/2<n) :
    encodePair (decodeLiteral n c h)=c := by
  unfold encodePair decodeLiteral
  by_cases odd : c%2=1
  · simp [odd]
    omega
  · simp [odd]
    omega

/-- Both coverage directions are needed.  In particular, no arbitrary raw row
may disappear under the witness for a finite formula. -/
def rowCodes {n : ℕ} (r : List ℕ) (C : Clause (Fin n)) : Prop :=
  ∀ c : ℕ, c∈r ↔ ∃ l∈C, encodePair l=c

def entireCodeRelation (n : ℕ) (rows : Rows) (F : Formula (Fin n)) : Prop :=
  (∀ r∈rows, ∃ C∈F, rowCodes r C) ∧ (∀ C∈F, ∃ r∈rows, rowCodes r C)

theorem relation_legal (n : ℕ) (rows : Rows) (F : Formula (Fin n))
    (h : entireCodeRelation n rows F) : legal n rows := by
  intro r hr c hc
  obtain ⟨C,_,eq⟩ := h.1 r hr
  obtain ⟨l,_,he⟩ := (eq c).mp hc
  rw [←he]
  exact encode_pair_legal l

theorem row_relation_decode (n : ℕ) (r : List ℕ) (C : Clause (Fin n))
    (h : ∀ x∈r,x/2<n) (e : rowCodes r C) : decodeRow n r h=C := by
  apply Finset.ext
  intro l
  rw [decodeRow_mem]
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨t,ht,he⟩ := (e x).mp hx
    subst x
    rw [decode_encode_pair] at eq
    exact eq ▸ ht
  · intro hl
    have hm := (e (encodePair l)).mpr ⟨l,hl,rfl⟩
    exact ⟨_,hm,decode_encode_pair l _⟩

theorem relation_decodes_formula (n : ℕ) (rows : Rows) (F : Formula (Fin n))
    (r : entireCodeRelation n rows F) :
    F=decodeFormula n rows (relation_legal n rows F r) := by
  apply Finset.ext
  intro C
  rw [decodeFormula_mem]
  constructor
  · intro hC
    obtain ⟨row,hr,eq⟩ := r.2 C hC
    exact ⟨row,hr,row_relation_decode n row C _ eq⟩
  · rintro ⟨row,hr,eq⟩
    obtain ⟨old,hold,hc⟩ := r.1 row hr
    have he := row_relation_decode n row old (relation_legal n rows F r row hr) hc
    rw [←eq,he]
    exact hold

theorem relation_unused (n : ℕ) (rows : Rows) (F : Formula (Fin n))
    (r : entireCodeRelation n rows F) : unused n rows=unusedCount F := by
  rw [relation_decodes_formula n rows F r,unused_exact]

#print axioms encode_pair_legal
#print axioms decode_encode_pair
#print axioms encode_decode_literal
#print axioms relation_decodes_formula
#print axioms relation_unused
end SharpETH.Fixed.CodeNormalization


