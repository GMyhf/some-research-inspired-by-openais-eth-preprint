import SharpFixedZeroCanonical
import CanonicalUnused

namespace SharpETH.Fixed.CodeNormalization
open SharpUpper.Canonical ZeroCanonical

def legal (n : ℕ) (rows : Rows) : Prop :=
  ∀ r ∈ rows, ∀ x ∈ r, x/2<n

def decodeLiteral (n code : ℕ) (h : code/2<n) : Fin n × Bool :=
  (⟨code/2,h⟩,decide (code%2=1))

def decodeRow (n : ℕ) (r : List ℕ) (h : ∀ x∈r, x/2<n) : Clause (Fin n) :=
  (r.attach.map (fun x=>decodeLiteral n x.val (h x.val x.property))).toFinset

def decodeFormula (n : ℕ) (rows : Rows) (h : legal n rows) : Formula (Fin n) :=
  (rows.attach.map (fun r=>decodeRow n r.val (h r.val r.property))).toFinset

theorem decodeRow_mem (n : ℕ) (r : List ℕ) (h : ∀ x∈r, x/2<n) (l : Fin n × Bool) :
    l∈decodeRow n r h ↔ ∃ (x : ℕ) (hx : x∈r), decodeLiteral n x (h x hx)=l := by
  simp only [decodeRow,List.mem_toFinset,List.mem_map]
  exact ⟨fun ⟨x,_,e⟩=>⟨x.val,x.property,e⟩,fun ⟨x,hx,e⟩=>⟨⟨x,hx⟩,by simp,e⟩⟩

theorem decodeFormula_mem (n : ℕ) (rows : Rows) (h : legal n rows) (C : Clause (Fin n)) :
    C∈decodeFormula n rows h ↔ ∃ (r : List ℕ) (hr : r∈rows), decodeRow n r (h r hr)=C := by
  simp only [decodeFormula,List.mem_toFinset,List.mem_map]
  exact ⟨fun ⟨r,_,e⟩=>⟨r.val,r.property,e⟩,fun ⟨r,hr,e⟩=>⟨⟨r,hr⟩,by simp,e⟩⟩

theorem decodeRow_width (n : ℕ) (r : List ℕ) (h : ∀ x∈r, x/2<n) :
    (decodeRow n r h).card ≤ r.length := by
  unfold decodeRow
  exact (List.toFinset_card_le _).trans (by simp)

theorem decode_width_uniform (n k : ℕ) (rows : Rows) (h : legal n rows)
    (width : ∀ r∈rows, r.length≤k) :
    ∀ C : decodeFormula n rows h, C.val.card≤k := by
  intro C
  obtain ⟨r,hr,eq⟩ := (decodeFormula_mem n rows h C.val).mp C.property
  rw [←eq]
  exact (decodeRow_width ..).trans (width r hr)

theorem decoded_semantics (n : ℕ) (rows : Rows) (h : legal n rows) (a : Fin n→Bool) :
    sourceOK (decodeFormula n rows h) a ↔
      ∀ (r : List ℕ) (hr : r∈rows), ∃ (x : ℕ) (hx : x∈r), a (decodeLiteral n x (h r hr x hx)).1 =
        (decodeLiteral n x (h r hr x hx)).2 := by
  constructor
  · intro all r hr
    let C : decodeFormula n rows h := ⟨_,(decodeFormula_mem n rows h _).mpr ⟨r,hr,rfl⟩⟩
    obtain ⟨l,hl,eq⟩ := all C
    obtain ⟨x,hx,he⟩ := (decodeRow_mem n r (h r hr) l).mp hl
    exact ⟨x,hx,he ▸ eq⟩
  · intro all C
    obtain ⟨r,hr,eq⟩ := (decodeFormula_mem n rows h C.val).mp C.property
    obtain ⟨x,hx,he⟩ := all r hr
    let l := decodeLiteral n x (h r hr x hx)
    have hl : l∈decodeRow n r (h r hr) := (decodeRow_mem ..).mpr ⟨x,hx,rfl⟩
    exact ⟨l,eq ▸ hl,he⟩

theorem legal_zero_rows (rows : Rows) (h : legal 0 rows) : ∀ r∈rows, r=[] := by
  intro r hr
  cases r with
  | nil => rfl
  | cons x xs => exact False.elim (Nat.not_lt_zero _ (h _ hr x (List.mem_cons_self ..)))

theorem normalized_zero_decoded (rows : Rows) (h : legal 0 rows) :
    normalizedAtZero rows (decodeFormula 0 rows h) := by
  refine ⟨legal_zero_rows rows h,?_⟩
  intro C
  rw [decodeFormula_mem]
  constructor
  · rintro ⟨r,hr,he⟩
    have z := legal_zero_rows rows h r hr
    exact ⟨r,hr,z,by subst r; exact he.symm⟩
  · rintro ⟨r,hr,z,he⟩
    subst r
    exact ⟨[],hr,he.symm⟩

open Paper7.NativeDfsControl.Files

theorem computes_decoded_zero :
    Computes (fun x : {r : Rows // legal 0 r} => source 0 x.val)
      (fun x=>oneBit (sourceCount (decodeFormula 0 x.val x.property))) :=
  (computes_zero_reply.reindex Subtype.val).congr
    (fun x=>zero_reply_exact x.val _ (normalized_zero_decoded x.val x.property))

def hasDecodedRows (n : ℕ) (rows : Rows) (h : legal n rows) (F : Formula (Fin n)) : Prop :=
  ∀ C : Clause (Fin n), C∈F ↔ ∃ (r : List ℕ) (hr : r∈rows),
    ∀ l, l∈C ↔ ∃ (x : ℕ) (hx : x∈r), decodeLiteral n x (h r hr x hx)=l

theorem represented_eq_decoder (n : ℕ) (rows : Rows) (h : legal n rows) (F : Formula (Fin n))
    (compat : hasDecodedRows n rows h F) : F=decodeFormula n rows h := by
  ext C
  rw [compat C,decodeFormula_mem]
  constructor
  · rintro ⟨r,hr,ports⟩
    exact ⟨r,hr,Finset.ext (fun l=> (decodeRow_mem ..).trans (ports l).symm)⟩
  · rintro ⟨r,hr,he⟩
    exact ⟨r,hr,fun l=>he ▸ decodeRow_mem n r (h r hr) l⟩

theorem used_iff_clause (F : Formula (Fin n)) (v : Fin n) :
    Used F v ↔ ∃ C : F, ∃ l ∈ C.val, l.1=v := by
  constructor
  · rintro ⟨⟨⟨C,u⟩,hu⟩⟩
    change u.val=v at hu
    obtain ⟨l,hl,e⟩ := Finset.mem_image.mp u.property
    exact ⟨C,l,hl,e.trans hu⟩
  · rintro ⟨C,l,hl,e⟩
    exact ⟨⟨⟨C,⟨l.1,Finset.mem_image.mpr ⟨l,hl,rfl⟩⟩⟩,e⟩⟩

theorem appears_exact (n : ℕ) (rows : Rows) (h : legal n rows) (v : Fin n) :
    appears rows v.val=true ↔ Used (decodeFormula n rows h) v := by
  rw [appears_iff,used_iff_clause]
  constructor
  · rintro ⟨r,hr,x,hx,he⟩
    let C := decodeRow n r (h r hr)
    have ch : C∈decodeFormula n rows h := (decodeFormula_mem ..).mpr ⟨r,hr,rfl⟩
    let l := decodeLiteral n x (h r hr x hx)
    have lh : l∈C := (decodeRow_mem ..).mpr ⟨x,hx,rfl⟩
    exact ⟨⟨C,ch⟩,l,lh,Fin.ext he⟩
  · rintro ⟨C,l,hl,he⟩
    obtain ⟨r,hr,heC⟩ := (decodeFormula_mem ..).mp C.property
    have hm : l∈decodeRow n r (h r hr) := heC.symm ▸ hl
    obtain ⟨x,hx,heL⟩ := (decodeRow_mem ..).mp hm
    exact ⟨r,hr,x,hx,congrArg Fin.val ((congrArg Prod.fst heL).trans he)⟩

theorem unused_exact (n : ℕ) (rows : Rows) (h : legal n rows) :
    unused n rows=unusedCount (decodeFormula n rows h) := by
  classical
  let p := fun v : Fin n => !(appears rows v.val)
  have same (v : Fin n) : p v = true ↔ ¬Used (decodeFormula n rows h) v := by
    change (!appears rows v.val)=true ↔ _
    simp only [Bool.not_eq_true']
    cases hv : appears rows v.val
    · simp only [true_iff]
      exact fun hU=> by simpa [hv] using (appears_exact n rows h v).mpr hU
    · simp only [Bool.true_eq_false,false_iff,not_not]
      exact (appears_exact n rows h v).mp hv
  let xs := (List.finRange n).filter p
  have eq : unused n rows=xs.length := by
    unfold unused usedMask xs p
    rw [←List.map_coe_finRange n,List.map_map,List.filter_map,List.length_map]
    rfl
  have nod : xs.Nodup := (List.nodup_finRange n).filter _
  rw [eq,←List.toFinset_card_of_nodup nod]
  let e : {v : Fin n // v∈xs.toFinset} ≃ {v : Fin n // ¬Used (decodeFormula n rows h) v} :=
    ⟨fun v=>⟨v.val,(same v.val).mp (List.mem_filter.mp (List.mem_toFinset.mp v.property)).2⟩,
     fun v=>⟨v.val,List.mem_toFinset.mpr
       (List.mem_filter.mpr ⟨List.mem_finRange _,(same v.val).mpr v.property⟩)⟩,
     fun _=>rfl,fun _=>rfl⟩
  simpa only [Fintype.card_coe,unusedCount] using Fintype.card_congr e

theorem unused_of_compatible (n : ℕ) (rows : Rows) (h : legal n rows) (F : Formula (Fin n))
    (compat : hasDecodedRows n rows h F) : unused n rows=unusedCount F := by
  rw [represented_eq_decoder n rows h F compat,unused_exact]

#print axioms decodeRow_mem
#print axioms decodeFormula_mem
#print axioms decode_width_uniform
#print axioms decoded_semantics
#print axioms normalized_zero_decoded
#print axioms computes_decoded_zero
#print axioms represented_eq_decoder
#print axioms appears_exact
#print axioms unused_exact
#print axioms unused_of_compatible
end SharpETH.Fixed.CodeNormalization


