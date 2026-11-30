import Paper7.AlgebraShiftedBoundary
import Paper7.AlgebraSourceCNFGraph

/-! Complete mode products, whole probes and every additive prefix inherit
the forced integer powers, for the same actually seated graph. -/

namespace Paper7.SourceSeats

open NativeNetwork NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket Finset
open scoped BigOperators

variable {a r b n:ℕ} {R:Type} [CommRing R]
variable (N:Net R) (E:Seat a r b ≃ N.E) (l:N.V→Word a r) (c:N.W→Word a r)
variable (lab:∀z:Seat a r b,(l (N.left (E z)),c (N.right (E z)))=cell z)
variable (force:∀q:Cell a r,∀j:Fin b,∀h:Bool,Positive N (E ((q,(j,0)),extreme a h)))
variable (φ:TruncatedProbeMenu.Base→+*R) (d:Fin a) (t:FinitePrecision.Word (a+1))
variable (ht:Active d.val t) (z:R)

theorem strong_total (d:Fin a) : r*(r^(a-1)*r^a*b)=r^a*r^a*b := by
  have h:a-1+1=a:=by have:=d.isLt;omega
  rw [show r*(r^(a-1)*r^a*b)=(r^(a-1)*r)*r^a*b by ring,←pow_succ,h]

include force φ ht in
theorem product_power (β:Address (symbols (r:=r) (b:=b) d) d.val n) :
    (2:R)^(r^a*r^a*b)∣∏g,contraction (SelectedRecurrence.childNet (symbols d) d.isLt t z
      (pack N E) (owners N E l c lab d) β g) := by
  rw [←strong_total (b:=b) d]
  have ee : r*(r^(a-1)*r^a*b)=∑_g:Fin r,r^(a-1)*r^a*b := by simp
  rw [ee,←prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun g _=>each_child N E l c lab force φ d t ht z β g

include force lab φ ht in
theorem probe_power (finite:(2:R)^(n+1)=0) :
    (2:R)^(r^a*r^a*b)∣deformation (pack N E).P (leftValue (pack N E)) (rightValue (pack N E))
      (weights (pack N E).P t z) := by
  rw [SelectedRecurrence.actual_children (symbols d) d.isLt t z (pack N E) (owners N E l c lab d)
    φ finite (printed d) ht]
  apply dvd_sum;intro β _
  split
  · exact product_power N E l c lab force φ d t ht z _
  · exact dvd_zero _

theorem integral_row {I:Type} (S:Finset I) (w v:I→R) (h:∀i∈S,(2:R)^n∣v i) :
    (2:R)^n∣∑i∈S,w i*v i :=
  dvd_sum (fun i hi=>dvd_mul_of_dvd_right (h i hi) _)

variable {U V:Type} [Fintype U] [Fintype V] (own:U×Bool→V) (row:V→Word a r) (col:U→Word a r)
variable (T:(v:V)→({e:U×Bool // own e=v}→Bool)→R) (ha:0<a)
variable (small:∀v w,16*SourceHost.oldLoad own row col v w<height a b)

noncomputable def paddedOwners (d:Fin a) :=
  owners (host own row col T b) (place own row col T ha small)
    (SourceHost.rowWord own row col (height a b)) (SourceHost.colWord own row col (height a b))
    (place_cell own row col T ha small) d

include φ ht in
theorem physical_child (β:Address (symbols (r:=r) (b:=b) d) d.val n) (g:Fin r) :
    (2:R)^(r^(a-1)*r^a*b)∣contraction (SelectedRecurrence.childNet (symbols d) d.isLt t z
      (pack _ (place own row col T ha small)) (paddedOwners own row col T ha small d) β g) :=
  each_child _ _ _ _ (place_cell own row col T ha small) (place_positive own row col T ha small) φ d t ht z β g

include φ ht in
theorem physical_probe (finite:(2:R)^(n+1)=0) :
    (2:R)^(r^a*r^a*b)∣deformation (pack _ (place own row col T ha small)).P
      (leftValue (pack _ (place own row col T ha small))) (rightValue (pack _ (place own row col T ha small)))
      (weights (pack _ (place own row col T ha small)).P t z) :=
  probe_power _ _ _ _ (place_cell own row col T ha small) (place_positive own row col T ha small) φ d t ht z finite

#print axioms product_power
#print axioms probe_power
#print axioms integral_row
#print axioms physical_child
#print axioms physical_probe

end Paper7.SourceSeats
