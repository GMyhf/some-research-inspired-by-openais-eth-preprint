import Paper7.NativePhysicalMeasuredDimensions
import Paper7.NativePhysicalPublicPrefix
import Paper7.NativePhysicalHeaderCounts
import Paper7.NativePhysicalObservations

/-! The original source contains its thirteen public integer fields,
the original argument and monic coefficients, and one compact graph,
symbol and mode table. Dimensions specific to a query are recovered
inside the program and never occupy an input field. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary ModeLabels SelectedRows NativeMoment NativePackets NativePacketPublicSource
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Stream
open PermissionExposedPublicPowers Polynomial FinitePrecision
open scoped Polynomial

def sourceDims (w ell n a B E d K p g t q i:ℕ):Fin 13→ℕ:=![w,ell,n,a,B,E,d,K,p,g,t,q,i]
def dx (i:Fin 13):Term 13:=.var i
def reserve (v:Fin 13→Term k):Term k:=
  let basic:=(((((.constant 200:Term k).plus (v 0)).plus (v 1)).plus (v 2)).plus (v 3)).plus (v 4)
  let rest:=(((((v 5).plus (v 6)).plus (v 7)).plus (v 8)).plus (v 9)).plus (v 10)
  let limits:=((basic.plus rest).plus (v 11)).plus (v 12)
  let span:=(v 5).plus (.constant 1)
  let payload:=(((v 1).plus (.constant 1)).times ((v 2).plus (.constant 1))).times (v 0)
  let graph:=(v 5).times (((v 4).plus (v 3)).plus (.constant 2))
  let labels:=((v 4).times ((.constant 2:Term k).times (v 3))).times (.constant 6)
  let modes:=(((v 0).times (v 7)).times span).times (v 4)
  (((((limits.plus ((.constant 2:Term k).times span)).plus payload).plus graph).plus labels).plus modes)
def budget (w ell n a B E d K p g t q i:ℕ):ℕ:=
  200+w+ell+n+a+B+(E+d+K+p+g+t)+q+i+2*(E+1)+(ell+1)*(n+1)*w+E*(B+a+2)+B*(2*a)*6+w*K*(E+1)*B

theorem reserved (v:Fin 13→Term k) (env:Fin k→ℕ):
    let t:=Family.Window.args v env
    (reserve v).eval env=budget (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) (t 9) (t 10) (t 11) (t 12):=by
  simp only [reserve,budget,Family.Window.args,Term.times_value,Term.plus,Term.eval,Bin.eval]

def orig (i:Fin 13):Term 18:=(dx i).up.up.up.up.up
def wb:Term 18:=(index (k:=13)).up.up.up.up
def expWidth:Term 18:=(index (k:=14)).up.up.up
def modeWidth:Term 18:=(index (k:=15)).up.up
def side:Term 18:=(index (k:=16)).up
def half:Term 18:=index
def span:Term 18:=(.constant 2:Term 18).times half
def ending:Term 18:=((orig 2).plus (.constant 1)).times (orig 0)
def coefficientAt:Term 18:=((orig 1).times ((orig 2).plus (.constant 1))).times (orig 0)
def payloadEnd:Term 18:=coefficientAt.plus ending
def labelAt:Term 18:=payloadEnd.plus ((orig 5).times ((wb.plus (orig 3)).plus (.constant 2)))
def modesAt:Term 18:=labelAt.plus (((orig 4).times ((.constant 2:Term 18).times (orig 3))).times (.constant 6))
def lanes:Lane (Term 18):=⟨reserve orig,reserve orig,payloadEnd,labelAt,wb,orig 3,orig 5,orig 8,orig 6,orig 9,side⟩
def modeBank:ModeBank (Term 18):=⟨modesAt,expWidth,orig 7,span⟩
def headDims:Fin 19→Term 18:=![orig 0,orig 1,orig 2,orig 3,orig 6,.constant 0,orig 7,expWidth,span,half,
  .constant 5,orig 9,.constant 64,.constant 0,((orig 6).plus (.constant 1)).plus modeWidth,orig 10,side,orig 11,orig 12]
def target:Plan 18:=package (headerPart lanes headDims) (payloadBytes lanes modeBank payloadEnd coefficientAt ending)
def script:Plan 13:=discover (reserve dx) (reserve dx) (dx 4) (dx 0) (dx 7) (dx 3) (dx 6) target
noncomputable def completeInput (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B E K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (e:Locations a B E) (Y X:Fin E→Bool)
    (z:Pairs a B) (d:Fin a) (β:Address (symbols z d) d.val K):List Bool:=
  payloadFile f hm degree arg++(geometry e Y X++(words z++addressFile z d β w.size))

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.reserved
