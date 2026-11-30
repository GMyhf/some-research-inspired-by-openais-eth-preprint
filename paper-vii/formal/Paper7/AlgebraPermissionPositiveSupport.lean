import Paper7.AlgebraPermissionPositiveCircuit

/-! Positive support for every true binary arithmetic gate, and the
balanced descent step with a context that admits every possible
replacement monomial of the chosen gate. -/
namespace Paper7.PermissionPositiveSupport
open Finset MvPolynomial TreeDescent PermissionSignedParts
open scoped Classical
noncomputable section
variable {I K:Type}[Field K][LinearOrder K][IsStrictOrderedRing K]
abbrev Mon (I:Type):=I→₀ℕ

theorem at_add {A B:P I K}(pa:Nonneg A)(pb:Nonneg B)(u:Mon I):
    u∈(A+B).support ↔ u∈A.support ∨ u∈B.support:=by
  simp only [mem_support_iff,coeff_add]
  constructor
  · contrapose!;rintro ⟨a,b⟩;rw [a,b,zero_add]
  · rintro (a|b)
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (pa u) a.symm) (pb u))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (pa u) (lt_of_le_of_ne (pb u) b.symm))

theorem at_mul {A B:P I K}(pa:Nonneg A)(pb:Nonneg B)(u:Mon I):
    u∈(A*B).support ↔ ∃v∈A.support,∃w∈B.support,v+w=u:=by
  constructor
  · intro m;exact Finset.mem_add.mp (support_mul A B m)
  · rintro ⟨v,va,w,wb,rfl⟩
    apply mem_support_iff.mpr;apply ne_of_gt;rw [coeff_mul]
    have pos:0<A.coeff v*B.coeff w:=mul_pos (lt_of_le_of_ne (pa _) (mem_support_iff.mp va).symm)
      (lt_of_le_of_ne (pb _) (mem_support_iff.mp wb).symm)
    have m:(v,w)∈Finset.antidiagonal (v+w):=mem_antidiagonal.mpr rfl
    exact pos.trans_le (single_le_sum (f:=fun a:Mon I×Mon I=>A.coeff a.1*B.coeff a.2)
      (fun a _=>mul_nonneg (pa _) (pb _)) m)

def frame (T A:P I K)(c:Mon I):Prop:=∀v∈A.support,v+c∈T.support

def hit (d:ℕ)(T:P I K)(bag:Finset (P I K))(a:Mon I):Prop:=
  ∃G∈bag,∃u∈G.support,∃v,u+v=a ∧ d≤3*u.degree ∧ 3*u.degree≤2*d ∧ frame T G v

def path (d:ℕ)(T:P I K)(bag:Finset (P I K))(A:P I K):Prop:=
  ∀u∈A.support,∀c,frame T A c→d≤3*u.degree→hit d T bag (u+c)

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem enlarge {d:ℕ}{T A:P I K}{b c:Finset (P I K)}(sub:b⊆c)(h:path d T b A):path d T c A:=by
  intro u mem k ins low
  obtain ⟨G,Gb,v,vG,z,eq,lo,hi,in_⟩:=h u mem k ins low
  exact ⟨G,sub Gb,v,vG,z,eq,lo,hi,in_⟩

theorem binary (op:Op)(d:ℕ)(T A B:P I K)(bag:Finset (P I K))(pa:Nonneg A)(pb:Nonneg B)
    (a:path d T bag A)(b:path d T bag B)(gate:op.eval A B∈bag):path d T bag (op.eval A B):=by
  intro u mem c ins lo
  by_cases hi:3*u.degree≤2*d
  · exact ⟨_,gate,u,mem,c,rfl,lo,hi,ins⟩
  · cases op with
    | add=>
      rcases (at_add pa pb _).mp mem with left|right
      · exact a u left c (fun v hv=>ins v ((at_add pa pb _).mpr (Or.inl hv))) lo
      · exact b u right c (fun v hv=>ins v ((at_add pa pb _).mpr (Or.inr hv))) lo
    | mul=>
      obtain ⟨v,va,w,wb,rfl⟩:=(at_mul pa pb _).mp mem
      have sum:(v+w).degree=v.degree+w.degree:=Finsupp.degree_add _ _
      by_cases larger:w.degree≤v.degree
      · have pass:frame T A (w+c):=fun r hr=>by
          rw [←add_assoc];exact ins _ ((at_mul pa pb _).mpr ⟨r,hr,w,wb,rfl⟩)
        simpa only [add_assoc] using a v va (w+c) pass (by omega)
      · have pass:frame T B (v+c):=fun r hr=>by
          rw [←add_assoc,add_comm r v];exact ins _ ((at_mul pa pb _).mpr ⟨v,va,r,hr,rfl⟩)
        have selected:=b w wb (v+c) pass (by omega)
        rwa [←add_assoc,add_comm w v] at selected

#print axioms at_add
#print axioms at_mul
#print axioms binary
end
end Paper7.PermissionPositiveSupport
