import Paper7.WilliamsIKWExtension

noncomputable section
namespace Paper7.WilliamsIKW.Extension
variable {F:Type} [Field F]
def determinant (s t:F):F:=s*t*(t-s)
theorem determinant_ne {s t:F} (hs:s≠0) (ht:t≠0) (ne:s≠t):determinant s t≠0:=
  mul_ne_zero (mul_ne_zero hs ht) (sub_ne_zero.mpr ne.symm)
def linear (x u v s t:F):F:=((u-x)*t^2-(v-x)*s^2)/determinant s t
def square (x u v s t:F):F:=(s*(v-x)-t*(u-x))/determinant s t
theorem interpolate {s t:F} (hs:s≠0) (ht:t≠0) (ne:s≠t) (x u v:F):
    x+linear x u v s t*s+square x u v s t*s^2=u ∧
    x+linear x u v s t*t+square x u v s t*t^2=v:=by
  have nn:=determinant_ne hs ht ne
  constructor <;>simp only [linear,square] <;>field_simp [nn] <;>unfold determinant <;>ring
theorem coefficients {s t:F} (hs:s≠0) (ht:t≠0) (ne:s≠t) (x a b:F):
    let u:=x+a*s+b*s^2;let v:=x+a*t+b*t^2
    linear x u v s t=a ∧ square x u v s t=b:=by
  have nn:=determinant_ne hs ht ne
  dsimp only
  constructor <;>simp only [linear,square] <;>field_simp [nn] <;>unfold determinant <;>ring
def evaluations (x:Fin m→F) (s t:F) (hs:s≠0) (ht:t≠0) (ne:s≠t):
    ((Fin m→F)×(Fin m→F)) ≃ ((Fin m→F)×(Fin m→F)) where
  toFun u:=(curve x u.1 u.2 s,curve x u.1 u.2 t)
  invFun u:=(fun j=>linear (x j) (u.1 j) (u.2 j) s t,fun j=>square (x j) (u.1 j) (u.2 j) s t)
  left_inv u:=Prod.ext (funext fun j=>(coefficients hs ht ne (x j) (u.1 j) (u.2 j)).1)
    (funext fun j=>(coefficients hs ht ne (x j) (u.1 j) (u.2 j)).2)
  right_inv u:=Prod.ext (funext fun j=>(interpolate hs ht ne (x j) (u.1 j) (u.2 j)).1)
    (funext fun j=>(interpolate hs ht ne (x j) (u.1 j) (u.2 j)).2)
def single (x:Fin m→F) (s:F) (hs:s≠0):((Fin m→F)×(Fin m→F)) ≃ ((Fin m→F)×(Fin m→F)) where
  toFun u:=(curve x u.1 u.2 s,u.2)
  invFun u:=(fun j=>(u.1 j-x j-u.2 j*s^2)/s,u.2)
  left_inv u:=by
    apply Prod.ext
    · funext j;dsimp [curve];field_simp [hs];ring
    · rfl
  right_inv u:=by
    apply Prod.ext
    · funext j;dsimp [curve];field_simp [hs];ring
    · rfl
end Paper7.WilliamsIKW.Extension
#print axioms Paper7.WilliamsIKW.Extension.evaluations
