import Paper7.NativePacketWeightRaw
import Paper7.NativePrefixThreshold

/-! The original raw choices and the fresh threshold bits form the
actual source of one fixed physical predicate. Every original coordinate
is selected by its two unchanged creation-basis indices. -/
namespace Paper7.NativePacketThreshold
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  NativeOriginalSourceFactors NativeWordJet
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial
attribute [local instance] Classical.propDecidable

def args:Fin 17→Term 19:=![.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,
  .var 9,.var 10,.var 11,.var 12,.var 13,.var 14,.var 15,.var 16]
def values (v:Fin 17→ℕ) (q i:ℕ):Fin 19→ℕ:=Fin.append v ![q,i]
def addressT:Term 19:=(Family.Window.term args NativePacketWeight.accumulatorT).plus
  ((Term.var 0).times (((Term.var 17).times ((Term.var 2).plus (.constant 1))).plus (.var 18)))
def flagT:Term 19:=NativePrefixThreshold.flagT (.var 0) addressT
@[irreducible] def family:Family 19:=NativePrefixThreshold.program NativePacketWeight.program args (.var 0) addressT

theorem arguments (v:Fin 17→ℕ) (q i:ℕ):Family.Window.args args (values v q i)=v:=by
  funext j;fin_cases j <;> rfl

theorem address (v:Fin 17→ℕ) (q i:ℕ):addressT.eval (values v q i)=
    slot (v 0) (NativePacketWeight.accumulatorT.eval v) (v 2+1) q i:=by
  simp only [addressT,Term.plus,Term.times_value,Term.eval,Bin.eval,Family.Window.term_value,arguments,slot]
  rfl

theorem accepts (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (printed:Printed L s) (small:d<a) (T:Word (a+1)) (active:Active d T)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (u:PacketCount.Raw L p g K) (y:Fin w→Bool)
    (z:NativeWords.Word (NativeOrder.Coeff f ell) w) (H groupWidth:ℕ)
    (width:∀h r k,dense β p h r k<2^H) (groupFit:groups≤2^(groupWidth+1)) (q:Fin ell) (i:Fin (n+1)):
    let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups
      (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
    let pv:=values v q.val i.val
    let xs:=BitStream.low w (FiniteThreshold.number y) []++
      NativePacketWeight.originalFile f hm degree L s β p g order x (equiv (AdjoinRoot f) w ell z)
        H groupWidth (NativePacketWeight.choiceWidth d K) (fun i=>FiniteThreshold.number (u i))
    rows 0 (NativeBinary.memory xs) (family.rows pv) (flagT.eval pv)=
      decide (PacketCount.Valid L s u ∧ FiniteThreshold.number y<
        (NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w ((finCongr degree).symm i,q)
          (PacketCount.weight L s small T z β p g x (PacketCount.readChoices L s u))).val):=by
  classical
  let v:=NativePacketWeight.parameters w ell n a d N K H groupWidth g.val groups
    (L.rows p g) (NativePacketWeight.choiceWidth d K) T.val
  let pv:=values v q.val i.val
  let xs:=NativePacketWeight.originalFile f hm degree L s β p g order x (equiv (AdjoinRoot f) w ell z)
    H groupWidth (NativePacketWeight.choiceWidth d K) (fun i=>FiniteThreshold.number (u i))
  let W:=PacketCount.weight L s small T z β p g x (PacketCount.readChoices L s u)
  let original:=if PacketCount.Valid L s u then W else 0
  let φ:=equiv (AdjoinRoot f) w ell
  let coordinate:=NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w ((finCongr degree).symm i,q)
  let answer:=coordinate original
  have raw:=NativePacketWeight.raw_output f hm degree L s printed small T active β p g order x u z H groupWidth width groupFit
  have mapped:φ original=(if PacketCount.Valid L s u then φ W else 0):=by
    simp only [original,apply_ite φ,map_zero]
  rw [←mapped] at raw
  have result: view (rows 0 (NativeBinary.memory xs) (NativePacketWeight.program.rows v))
      (slot w (NativePacketWeight.accumulatorT.eval v) (n+1) q i) w=encode w answer:=by
    have coordinates:=(raw q i q.isLt i.isLt).trans
      (congrArg (encode w) (component f hm degree _ q i))
    rw [original_coordinate] at coordinates
    exact coordinates
  have computed:view (rows 0 (NativeBinary.memory xs) (NativePacketWeight.program.rows (Family.Window.args args pv)))
      (addressT.eval pv) ((Term.var 0).eval pv)=encode ((Term.var 0).eval pv) answer:=by
    rw [arguments,address]
    exact result
  have run:=NativePrefixThreshold.value NativePacketWeight.program args (.var 0) addressT pv xs y answer computed
  have number:answer=(if PacketCount.Valid L s u then coordinate W else 0):=by
    simp only [answer,original,apply_ite coordinate,map_zero]
  have acceptance:decide (FiniteThreshold.number y<answer.val)=
      decide (PacketCount.Valid L s u ∧ FiniteThreshold.number y<(coordinate W).val):=by
    rw [number]
    by_cases valid:PacketCount.Valid L s u
    · simp [valid]
    · simp [valid]
  dsimp only
  rw [family]
  exact run.trans acceptance

#print axioms accepts
end Paper7.NativePacketThreshold
