import Paper7.DegreeThreePlaneGeometry

/-! Planar segments can be joined along a full seam. A segment in a
closed half-plane can meet its extreme side only at an endpoint unless
it runs along that side. Shared seam points are literal grid vertices. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing
namespace Mesh
inductive Axis|x|y
def coord:Axis→Point→ℤ|.x,p=>p.1|.y,p=>p.2
def field:Axis→RealPoint→ℝ|.x,p=>p.1|.y,p=>p.2
@[simp] theorem field_real (q:Axis) (p:Point):field q (real p)=(coord q p:ℝ):=by cases q <;>rfl
def At (p:RealPoint) (a b:Point):Prop:=p=real a ∨ p=real b
theorem real_injective:Function.Injective real:=by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  have a:(x:ℝ)=(z:ℝ):=congrArg Prod.fst h
  have b:(y:ℝ)=(w:ℝ):=congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast a) (by exact_mod_cast b)
private theorem weighted (q:Axis) {a b:Point} {p:RealPoint} {t:ℝ}
    (hx:p.1=(1-t)*(a.1:ℝ)+t*b.1) (hy:p.2=(1-t)*(a.2:ℝ)+t*b.2):
    field q p=(1-t)*(coord q a:ℝ)+t*(coord q b:ℝ):=by cases q <;>assumption
private theorem zeroEnd {a b:Point} {p:RealPoint} {t:ℝ} (hx:p.1=(1-t)*(a.1:ℝ)+t*b.1)
    (hy:p.2=(1-t)*(a.2:ℝ)+t*b.2) (ends:t=0 ∨ t=1):At p a b:=by
  rcases ends with e|e
  · left;apply Prod.ext <;>simp only [e,sub_zero,one_mul,zero_mul,add_zero] at hx hy <;>assumption
  · right;apply Prod.ext <;>simp only [e,sub_self,zero_mul,one_mul,zero_add] at hx hy <;>assumption
private theorem extreme {a b t c:ℝ} (lo:0≤t) (hi:t≤1) (aa:a≤c) (bb:b≤c)
    (strict:a<c ∨ b<c) (h:c≤(1-t)*a+t*b):t=0 ∨ t=1:=by
  by_cases t0:t=0
  · exact .inl t0
  by_cases t1:t=1
  · exact .inr t1
  have u:0<t:=lt_of_le_of_ne lo (Ne.symm t0)
  have v:0<1-t:=sub_pos.mpr (lt_of_le_of_ne hi t1)
  rcases strict with e|e
  · nlinarith only [h,mul_pos v (sub_pos.mpr e),mul_nonneg lo (sub_nonneg.mpr bb)]
  · nlinarith only [h,mul_nonneg v.le (sub_nonneg.mpr aa),mul_pos u (sub_pos.mpr e)]

theorem upper (q:Axis) {a b:Point} {p:RealPoint} {c:ℤ} (ha:coord q a≤c) (hb:coord q b≤c)
    (on_:On a b p):field q p≤c:=by
  obtain ⟨t,lo,hi,hx,hy⟩:=on_;rw [weighted q hx hy]
  have aa:(coord q a:ℝ)≤c:=by exact_mod_cast ha
  have bb:(coord q b:ℝ)≤c:=by exact_mod_cast hb
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr aa),mul_nonneg lo (sub_nonneg.mpr bb)]
theorem lower (q:Axis) {a b:Point} {p:RealPoint} {c:ℤ} (ha:c≤coord q a) (hb:c≤coord q b)
    (on_:On a b p):c≤field q p:=by
  obtain ⟨t,lo,hi,hx,hy⟩:=on_;rw [weighted q hx hy]
  have aa:(c:ℝ)≤coord q a:=by exact_mod_cast ha
  have bb:(c:ℝ)≤coord q b:=by exact_mod_cast hb
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr aa),mul_nonneg lo (sub_nonneg.mpr bb)]
theorem hit_upper (q:Axis) {a b:Point} {p:RealPoint} {c:ℤ} (ha:coord q a≤c) (hb:coord q b≤c)
    (ne:coord q a<c ∨ coord q b<c) (on_:On a b p) (hit:(c:ℝ)≤field q p):At p a b:=by
  obtain ⟨t,lo,hi,hx,hy⟩:=on_;rw [weighted q hx hy] at hit
  apply zeroEnd hx hy (extreme lo hi (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast ne) hit)
theorem hit_lower (q:Axis) {a b:Point} {p:RealPoint} {c:ℤ} (ha:c≤coord q a) (hb:c≤coord q b)
    (ne:c<coord q a ∨ c<coord q b) (on_:On a b p) (hit:field q p≤c):At p a b:=by
  obtain ⟨t,lo,hi,hx,hy⟩:=on_;rw [weighted q hx hy] at hit
  have aa:(c:ℝ)≤coord q a:=by exact_mod_cast ha
  have bb:(c:ℝ)≤coord q b:=by exact_mod_cast hb
  have strict : (c:ℝ)<coord q a ∨ (c:ℝ)<coord q b:=by exact_mod_cast ne
  have inv:-(c:ℝ)≤(1-t)* -(coord q a:ℝ)+t* -(coord q b:ℝ):=by linarith only [hit]
  exact zeroEnd hx hy (extreme lo hi (neg_le_neg aa) (neg_le_neg bb) (strict.imp neg_lt_neg neg_lt_neg) inv)

structure Layout (I:Type) where
  vertex:Point→Prop
  s:I→Point
  d:I→Point
  endpoints:∀e,vertex (s e) ∧ vertex (d e) ∧ s e≠d e
  clear:∀e v,vertex v→On (s e) (d e) (real v)→At (real v) (s e) (d e)
  separate:∀e f,e≠f→∀p,On (s e) (d e) p→On (s f) (d f) p→At p (s e) (d e) ∧ At p (s f) (d f)
namespace Layout
variable {I J:Type}
structure Below (A:Layout I) (q:Axis) (c:ℤ):Prop where
  bound:∀v,A.vertex v→coord q v≤c
  strict:∀e,coord q (A.s e)<c ∨ coord q (A.d e)<c
structure Above (A:Layout I) (q:Axis) (c:ℤ):Prop where
  bound:∀v,A.vertex v→c≤coord q v
  strict:∀e,c<coord q (A.s e) ∨ c<coord q (A.d e)

def join (A:Layout I) (B:Layout J) (q:Axis) (c:ℤ) (low:Below A q c) (high:Above B q c):Layout (I⊕J) where
  vertex v:=A.vertex v ∨ B.vertex v
  s:=Sum.elim A.s B.s
  d:=Sum.elim A.d B.d
  endpoints:=by
    rintro (e|e)
    · exact ⟨.inl (A.endpoints e).1,.inl (A.endpoints e).2.1,(A.endpoints e).2.2⟩
    · exact ⟨.inr (B.endpoints e).1,.inr (B.endpoints e).2.1,(B.endpoints e).2.2⟩
  clear:=by
    rintro (e|e) v (inA|inB) h
    · exact A.clear e v inA h
    · exact hit_upper q (low.bound _ (A.endpoints e).1) (low.bound _ (A.endpoints e).2.1) (low.strict e) h
        (by rw [field_real];exact_mod_cast high.bound v inB)
    · exact hit_lower q (high.bound _ (B.endpoints e).1) (high.bound _ (B.endpoints e).2.1) (high.strict e) h
        (by rw [field_real];exact_mod_cast low.bound v inA)
    · exact B.clear e v inB h
  separate:=by
    have mixed (e:I) (f:J) (p:RealPoint) (h:On (A.s e) (A.d e) p) (z:On (B.s f) (B.d f) p):
        At p (A.s e) (A.d e) ∧ At p (B.s f) (B.d f):=by
      have a:=low.bound _ (A.endpoints e).1;have b:=low.bound _ (A.endpoints e).2.1
      have u:=high.bound _ (B.endpoints f).1;have v:=high.bound _ (B.endpoints f).2.1
      exact ⟨hit_upper q a b (low.strict _) h (lower q u v z),hit_lower q u v (high.strict _) z (upper q a b h)⟩
    rintro (e|e) (f|f) ne p h z
    · exact A.separate e f (fun l=>ne (congrArg Sum.inl l)) p h z
    · exact mixed e f p h z
    · exact (mixed f e p z h).symm
    · exact B.separate e f (fun l=>ne (congrArg Sum.inr l)) p h z
end Layout
end Mesh
end Paper7.DegreeThreeHamiltonian.PlaneDrawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Layout.join
