import Paper7.FourCloneMomentMarginalInteger
import Paper7.FourCloneMomentClearedCoefficient
import Paper7.FourCloneMomentNaturalWork
import Paper7.FourCloneMomentBinomial

/-! Compute the first-coefficient readout from the original private
bits using the marked bounded-degree marginals. The odd denominator
and kernel are computed once per list. This algorithm returns the
joint linear readouts directly. -/
noncomputable section
namespace Paper7.FourCloneMoment.Joint
open NativeNetwork NativePackets NativeTiles ModeLabels FinitePrecision DenseIndexed
  ProbeDerivative MarkedRows NaturalWork
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (room:1<a) (pr:Printed O.tiles s) (sep:Routing.separate F)
  (miss:∀v,¬Routing.last_ F (CNF.pinWire G v)) (p:ℕ) (k:Fin B) (u:Tile 0) (b:ℕ)
def paidGap (i:rows_ O.tiles s k u):Paid ℕ:=
  let q:=NaturalWork.power (gapNat O.tiles s live k u i) (b+1)
  ⟨q.val,q.ops+5⟩
def den:=collect true Finset.univ (paidGap G reg σ F O s live k u b)
def lifted {w:ℕ} (q:Paid (Word w)):Paid ℕ:=⟨q.val.val,q.ops+1⟩
def mark (den c powA powB:ℕ) (i:rows_ O.tiles s k u):Paid ℕ:=
  let v:=paidGap G reg σ F O s live k u b i
  let t:=magnitudeCode G reg σ F O (dst s k u) p c k i
  ⟨(den/v.val)*c*powA*powB*t.val,v.ops+t.ops+9⟩
def output:Paid ℕ:=
  let d:=den G reg σ F O s live k u b
  let ker:=kernelMagnitude a p
  let ca:=NaturalWork.power 2 (a+1);let cb:=NaturalWork.power 2 b
  let ys:=collect false Finset.univ (mark G reg σ F O s live p k u b d.val ker.val ca.val cb.val)
  let zs:=collect true ((Finset.univ.erase (dst s k u)).erase (src s k u)) (fun g=>lifted (CNF.baseCode G reg σ F O g p))
  let mom:=lifted (CNF.momentCode G reg σ F O p s k u b)
  ⟨ys.val*(mom.val*zs.val),d.ops+(kernelTable a p).additions+ca.ops+cb.ops+ys.ops+zs.ops+mom.ops+3⟩
theorem gap_value (i:rows_ O.tiles s k u):
    (paidGap G reg σ F O s live k u b i).val=(gapNat O.tiles s live k u i)^(b+1):=(power_exact ..).1
theorem denominator_value:(den G reg σ F O s live k u b).val=U O.tiles s live k u b:=by
  rw [den,(amount _ _).1];exact Finset.prod_congr rfl (fun i _=>gap_value G reg σ F O s live k u b i)
theorem exact_word (v:ℕ) (small:v<2^p):((v:Word p).val)=v:=by rw [ZMod.val_natCast,Nat.mod_eq_of_lt small]
include pr sep miss in
theorem output_value (baseSize:∀g,CNF.baseNat G reg σ F O g<2^p)
    (momentSize:CNF.momentNat G reg σ F O s k u b<2^p) (kernelSize:(Kernel.binomial a).natAbs<2^p):
    (output G reg σ F O s live p k u b).val=cleared G reg σ F O s live k u b:=by
  have marked (i:rows_ O.tiles s k u):
      (mark G reg σ F O s live p k u b (U O.tiles s live k u b) (Kernel.binomial a).natAbs (2^(a+1)) (2^b) i).val=
      rowAmount G reg σ F O s live k u b i:=by
    unfold mark rowAmount;dsimp only;rw [gap_value,magnitude_value G reg σ F O s live pr _ sep miss p (baseSize _)]
  unfold output cleared;dsimp only
  rw [denominator_value,(power_exact ..).1,(power_exact ..).1,magnitude a p,exact_word p _ kernelSize,(amount _ _).2,(amount _ _).1]
  apply congrArg₂ (·*·) (Finset.sum_congr rfl (fun i _=>marked i));apply congrArg₂ (·*·)
  · unfold lifted;rw [CNF.moment_val,exact_word p _ momentSize]
  · apply Finset.prod_congr rfl;intro j _;unfold lifted;rw [CNF.base_val,exact_word p _ (baseSize j)]
def ticketOps (m L B r a b:ℕ):ℕ:=
  let gap:=2*(b+1)+6
  let row:=1+m*114690+2*marginalOps m L B+7
  (1+L*(gap+1))+2*L^2+(2*(a+1)+1)+(2*b+1)+(1+L*(gap+row+10))+
    (1+r*(3+m*114690))+(2+L*(122886+b+m*114690))+3
theorem charged:(output G reg σ F O s live p k u b).ops≤ticketOps (Fintype.card (CNF.Wire G)) (2^a) B r a b:=by
  let L:=2^a;let m:=Fintype.card (CNF.Wire G);let gap:=2*(b+1)+6
  let row:=1+m*114690+2*marginalOps m L B+7
  have each (i:rows_ O.tiles s k u):(paidGap G reg σ F O s live k u b i).ops=gap:=by
    change (NaturalWork.power _ _).ops+5=_;rw [(power_exact ..).2]
  have Llim:=row_count O.tiles s k u
  have rec_ {f:rows_ O.tiles s k u→Paid ℕ} (plus:Bool) (c:ℕ) (cap:∀i,(f i).ops≤c):
      (collect plus Finset.univ f).ops≤1+L*(c+1):=by
    apply (NaturalWork.price plus Finset.univ f c cap).trans
    rw [Finset.card_univ];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ Llim) _
  have du: (den G reg σ F O s live k u b).ops≤1+L*(gap+1):=rec_ true gap (fun i=>(each i).le)
  have term (d c a' b':ℕ) (i:rows_ O.tiles s k u):(mark G reg σ F O s live p k u b d c a' b' i).ops≤gap+row+9:=by
    change (paidGap G reg σ F O s live k u b i).ops+_+9≤_;rw [each];have lim:=magnitude_price G reg σ F O _ p c k i
    exact Nat.add_le_add_right (Nat.add_le_add_left lim _) _
  have ys:=rec_ false (gap+row+9) (term (den G reg σ F O s live k u b).val (kernelMagnitude a p).val (NaturalWork.power 2 (a+1)).val (NaturalWork.power 2 b).val)
  let gs:=(Finset.univ.erase (dst s k u)).erase (src s k u)
  let z:=fun g=>lifted (CNF.baseCode G reg σ F O g p)
  have zcap (g:Fin r):(z g).ops≤2+m*114690:=by have h:=CNF.base_ops G reg σ F O g p;change _+1≤_;dsimp only [m];omega
  have zlim:gs.card≤r:=(Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have zs: (collect true gs z).ops≤1+r*(3+m*114690):=by
    apply (NaturalWork.price true gs z _ zcap).trans;have lk:=Nat.mul_le_mul_right (2+m*114690+1) zlim;have eq_:2+m*114690+1=3+m*114690:=by omega
    rw [eq_] at lk ⊢;omega
  have mo:=CNF.moment_ops G reg σ F O p s live k u b
  have ke:=binomial_additions a p
  have pa:=(power_exact 2 (a+1)).2;have pb:=(power_exact 2 b).2
  rw [show gap+row+9+1=gap+row+10 by omega] at ys
  unfold output ticketOps;dsimp only [lifted];dsimp only [L,m,gap,row,z,gs,lifted] at du ys zs;omega
end Paper7.FourCloneMoment.Joint
#print axioms Paper7.FourCloneMoment.Joint.output_value
#print axioms Paper7.FourCloneMoment.Joint.charged
