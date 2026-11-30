import Paper7.FinitePrecisionSignedUnits

/-! A marker column has one dense public name. Its representative is
the packet in its two-element orbit with zero leading bit. Its actual
unit sign is the parity test on the two remaining binary words. -/
namespace Paper7.DNNF.Explicit.NativeMarker
open MarkerBatch MarkerHost
variable {a K:ℕ}

def normal (x:Vec a) (g:Pkt a):Vec a:=if g.1=0 then g.2 else g.2+x
theorem plus_twice (p x:Vec a):p+x+x=p:=by
  funext i;change (p i+x i)+x i=p i;rw [add_assoc,bit_double,add_zero]
theorem both (x:Vec a) (g:Pkt a):normal x (g+u x)=normal x g:=by
  rcases g with ⟨t,v⟩
  rcases bit_cases t with h|h <;>subst t <;>simp [normal,u,plus_twice,bit_double]
theorem component_normal (x b:Vec a) (g:Pkt a):normal x (component x b g)=normal x g:=by
  rw [component];split
  · rfl
  · exact both .. 
theorem original_component (x b:Vec a) (g:Pkt a):component x b (0,normal x g)=component x b g:=by
  obtain ⟨t,v⟩:=g
  rcases bit_cases t with h|h
  · subst t;rfl
  · subst t
    have eq:((1,v):Pkt a)+u x=(0,v+x):=Prod.ext (bit_double _) rfl
    simpa only [normal,one_ne_zero,if_false,←eq] using paired_component x b ((1,v):Pkt a)

def name (x:Fin (2^a)) (b:Vec a):Clause x b≃Vec a where
  toFun p:=normal (encode x) p.val
  invFun d:=⟨component (encode x) b (0,d),component_is_clause ..⟩
  left_inv p:=by
    apply Subtype.ext
    change component (encode x) b (0,normal (encode x) p.val)=p.val
    rw [original_component,component,if_pos p.property]
  right_inv d:=by
    change normal (encode x) (component (encode x) b (0,d))=d
    rw [component_normal];rfl
theorem sign_key (x b d:Vec a):decide (sign (component x b (0,d))=1)=decide (dot b d=0):=by
  have f:ell x b (0,d)=dot b d:=by simp [ell]
  rw [component,f];by_cases h:dot b d=0
  · rw [if_pos h];simp [sign,h]
  · rw [if_neg h];simp [sign,u,h]

abbrev Key (K a:ℕ):=Fin K × Fin (2^a) × Vec a × Vec a
def unitKey:Units K a≃Key K a where
  toFun p:=(p.1,p.2.1,p.2.2.1,name p.2.1 p.2.2.1 p.2.2.2)
  invFun p:=⟨p.1,p.2.1,p.2.2.1,(name p.2.1 p.2.2.1).symm p.2.2.2⟩
  left_inv p:=by rcases p with ⟨k,x,b,c⟩;simp
  right_inv p:=by rcases p with ⟨k,x,b,c⟩;simp

theorem sign (v:Key K a):polarity (unitKey.symm v)=decide (dot v.2.2.1 v.2.2.2=0):=sign_key ..
theorem port_key (k:Fin K) (x:Fin (2^a)) (b:Vec a) (g:Pkt a):
    unitKey (port k x (b,g)).1=(k,x,b,normal (encode x) g):=by
  change (k,x,b,normal (encode x) (component (encode x) b g))=_
  rw [component_normal]
theorem physical_side (k:Fin K) (x:Fin (2^a)) (b:Vec a) (g:Pkt a):
    (port k x (b,g)).2=decide (dot b (normal (encode x) g)=g.1):=by
  change decide (ell (encode x) b g=0)=_
  obtain ⟨t,v⟩:=g
  rcases bit_cases t with h|h
  · subst t;simp [ell,normal]
  · subst t
    simp only [normal,one_ne_zero,if_false,ell,mul_one,dot_add_right]
    generalize dot b (encode x)=c;generalize dot b v=d
    rcases bit_cases c with hc|hc <;>rcases bit_cases d with hd|hd <;>rw [hc,hd] <;>decide

end Paper7.DNNF.Explicit.NativeMarker
#print axioms Paper7.DNNF.Explicit.NativeMarker.port_key
#print axioms Paper7.DNNF.Explicit.NativeMarker.sign
