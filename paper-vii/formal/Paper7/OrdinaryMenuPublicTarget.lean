import Paper7.OrdinaryMenuPublicChart
import Paper7.OrdinaryMenuProbeGeometry
import Paper7.OrdinaryMenuFreshOrder

/-! A probe target has a physical name for every variable, clause,
subdivision and real wire. Raw edge order is the public packet and slot
order. The auxiliary enumeration of packet identifiers cancels from every
matrix-row slot and every column-bit pointer. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open SourceSeats SourceHost SourceFilling NativeNetwork NativePackets MarkerBatch MarkerHost
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuProbe
open scoped Classical

variable {a h:ℕ} {U V:Type} [Fintype U] [Fintype V]
  (own:U×Bool→V) (l:V→Word a 64) (c:U→Word a 64) (w:Order U) (v:Order V)
  (ha:0<a) (room:∀i j,adjust (oldLoad own l c i j)≤height a (OrdinaryMenu.baselineQuarter a h))
abbrev rows:= (v.sum ((newNames (h:=h) own l c).prod Order.bool)).sum ((unitNames a h).prod Order.bool)
abbrev cols:= (w.sum (newNames (h:=h) own l c)).sum (unitNames a h)
variable (D:Probe.Data) (T:OrdinaryMenu.Tensors own (NativeDfsActive.History.Integral D.s D.ell))
abbrev names:= (seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).name.trans (MarkedSeats.wire (halves (h:=h) ha) (OrdinaryMenu.baseline (h:=h) own l c T) (base own l c room w))

def target (t:FinitePrecision.Word (a+1)):Target where
  field:=D
  N:=OrdinaryMenu.graph (h:=h) own l c T
  m:=(seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).n
  v:=(rows own l c v (h:=h)).n
  c:=(cols own l c w (h:=h)).n
  edges:=names own l c w ha room D T
  lefts:=(rows own l c v).name
  rights:=(cols own l c w).name
  a:=a
  B:=pages a 64 (2*OrdinaryMenu.baselineQuarter a h)
  F:=packed own l c T w ha room
  t:=t

theorem row_name (t:FinitePrecision.Word (a+1)) (i:Fin (seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).n):
    ((target own l c w v ha room D T t).F.rowWire.symm ((target own l c w v ha room D T t).edges i)).2=((seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).name i).2:=by
  let e:=MarkedSeats.wire (halves (h:=h) ha) (OrdinaryMenu.baseline (h:=h) own l c T) (base own l c room w)
  change (((seatChart a 64 (2*OrdinaryMenu.baselineQuarter a h)).trans e).symm (e ((seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).name i))).2=_
  exact congrArg Prod.snd (e.symm_apply_apply ((seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).name i))

theorem column_name (t:FinitePrecision.Word (a+1)) (i:Fin (seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).n) (j:Fin (2^a)):
    (((target own l c w v ha room D T t).edge i).col j).val=((seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).name.symm (((seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).name i).1,j)).val:=by
  let e:=MarkedSeats.wire (halves (h:=h) ha) (OrdinaryMenu.baseline (h:=h) own l c T) (base own l c room w)
  let z:=(seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).name i
  let pos:=((seatChart a 64 (2*OrdinaryMenu.baselineQuarter a h)).trans e).symm (e z)
  change (((seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).name.trans e).symm (e (page a 64 (2*OrdinaryMenu.baselineQuarter a h) pos.1,j))).val=_
  have place:page a 64 (2*OrdinaryMenu.baselineQuarter a h) pos.1=z.1:=by
    change page a 64 (2*OrdinaryMenu.baselineQuarter a h) (((seatChart a 64 (2*OrdinaryMenu.baselineQuarter a h)).trans e).symm (e z)).1=_
    simp only [Equiv.symm_trans_apply,Equiv.symm_apply_apply];apply Equiv.apply_symm_apply
  simp only [Equiv.symm_trans_apply,Equiv.symm_apply_apply,place,z]
end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuPublic.row_name
#print axioms Paper7.OrdinaryMenuPublic.column_name
