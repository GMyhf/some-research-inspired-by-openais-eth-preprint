import Paper7.OrdinaryMenuPublicRank
import Paper7.FinitePrecisionSignedUnits
import Paper7.FinitePrecisionMarkedSeats

/-! A marker's subdivision column is a pair of packet records differing
by u(x). Its representative with first bit zero gives an ordinary a-bit
name shared by both records, even when the pinned record has first bit one. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.MarkerNames
open MarkerBatch MarkerHost NativePackets SourceSeats
open scoped Classical BigOperators
variable {a:ℕ}
def origin (x:Vec a)(g:Pkt a):Pkt a:=if g.1=0 then g else g+u x
theorem origin_fst(x:Vec a)(g:Pkt a):(origin x g).1=0:=by
  rcases bit_cases g.1 with z|o
  · simp [origin,z]
  · simp only [origin,o,one_ne_zero,if_false,Prod.fst_add,u];decide
theorem origin_pair(x:Vec a)(g:Pkt a):origin x (g+u x)=origin x g:=by
  rcases bit_cases g.1 with z|o
  · rw [origin,if_neg (by simp [u,z]),columns_equal,origin,if_pos z]
  · rw [origin,if_pos (by change g.1+1=0;rw [o];decide),origin,if_neg (o ▸ one_ne_zero)]
theorem origin_component(x b:Vec a)(g:Pkt a):origin x (component x b g)=origin x g:=by
  unfold component;split; rfl;exact origin_pair .. 
theorem component_origin(x b:Vec a)(g:Pkt a):component x b (origin x g)=component x b g:=by
  unfold origin;split; rfl;exact paired_component ..
def named(x:Fin (2^a))(b:Vec a):Vec a≃Clause x b where
  toFun y:=⟨component (encode x) b (0,y),component_is_clause ..⟩
  invFun g:=(origin (encode x) g.val).2
  left_inv y:=by
    change (origin (encode x) (component (encode x) b (0,y))).2=y
    rw [origin_component];simp [origin]
  right_inv g:=by
    apply Subtype.ext
    change component (encode x) b (0,(origin (encode x) g.val).2)=g.val
    have e:((0,(origin (encode x) g.val).2):Pkt a)=origin (encode x) g.val:=Prod.ext (origin_fst ..).symm rfl
    rw [e,component_origin,component,if_pos g.property]
def tags (a K:ℕ):Fin K×(Fin (2^a)×(Vec a×Vec a))≃Units K a where
  toFun v:=⟨v.1,v.2.1,v.2.2.1,named v.2.1 v.2.2.1 v.2.2.2⟩
  invFun v:=(v.1,v.2.1,v.2.2.1,(named v.2.1 v.2.2.1).symm v.2.2.2)
  left_inv x:=by simp
  right_inv x:=by simp
theorem actual {K:ℕ}(k:Fin K)(x:Fin (2^a))(b:Vec a)(g:Pkt a):
    (tags a K).symm (port k x (b,g)).1=(k,x,b,(origin (encode x) g).2):=by
  change (k,x,b,(origin (encode x) (component (encode x) b g)).2)=_
  rw [origin_component]
theorem pin {K:ℕ}(v:Units K a):
    polarity v=decide (v.2.2.2.val.1=0):=by
  rcases bit_cases v.2.2.2.val.1 with q|q <;>simp [polarity,sign,q]
end Paper7.OrdinaryMenuPublic.MarkerNames
#print axioms Paper7.OrdinaryMenuPublic.MarkerNames.named
#print axioms Paper7.OrdinaryMenuPublic.MarkerNames.actual
