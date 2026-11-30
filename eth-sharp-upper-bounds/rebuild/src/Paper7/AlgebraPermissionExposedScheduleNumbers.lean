import Paper7.AlgebraPermissionExposedAllocationBudget
import Paper7.AlgebraPermissionExposedGreedyGeometry

/-! The published linear schedule is characterized by an explicit
bounded test on three public integers. Once it succeeds, the binary
bucket count has one set bit and the binary reserve count has exactly
two set bits at prescribed offsets. -/
namespace Paper7.PermissionExposedScheduleNumbers
open PermissionUniversalLinearSize PermissionUniversalSchedule PermissionExposedAllocationBudget

def lower (s m:ℕ):=constant*base s m
def limit (s m:ℕ):=(2^131072+2*constant)*base s m
def short_ (f:ℕ):=2*f-2
def shift (l f:ℕ):=l-(13*(2*f)+4)+short_ f
def Chosen (s m l pow f:ℕ):Prop:=
  131072≤l ∧ pow=2^l ∧ lower s m≤pow ∧ (l=131072 ∨ pow<2*lower s m) ∧ f*131072≤l ∧ l<(f+1)*131072

theorem exactly (s m l p f:ℕ):Chosen s m l p f ↔ l=exp s m ∧ p=2^(exp s m) ∧ f=exp s m/131072:=by
  let z:=lower s m;let h:=Nat.clog 2 z
  constructor
  · rintro ⟨floor,pow,up,round,lo,hi⟩
    have exact_:f=l/131072:=(Nat.div_eq_of_lt_le lo hi).symm
    have low:h≤l:=(Nat.clog_le_iff_le_pow (by decide)).mpr (up.trans_eq pow)
    have lamb:l=max 131072 h:=by
      rcases round with eq|sharp
      · exact eq.trans (max_eq_left (eq ▸ low)).symm
      · apply le_antisymm _ (max_le floor low)
        by_contra no
        have lt:h<l:=by omega
        have pow_:z≤2^(l-1):=(Nat.le_pow_clog (by decide) z).trans (Nat.pow_le_pow_right (by decide) (by omega))
        have step:2^(l-1)*2=2^l:=by rw [←pow_succ,show l-1+1=l by omega]
        change p<2*z at sharp;omega
    exact ⟨lamb,pow.trans (congrArg (2^·) lamb),exact_.trans (congrArg (·/131072) lamb)⟩
  · rintro ⟨rfl,rfl,rfl⟩
    let L:=exp s m
    have fl:131072≤L:=(bounds s m).1
    have lo:z≤2^L:=(bounds s m).2.1
    have cases_: L=131072 ∨ 2^L<2*z:=by
      by_cases eq:L=131072
      · exact .inl eq
      · right
        have formula:L=max 131072 h:=rfl
        have same:L=h:=by omega
        have prev:2^(L-1)<z:=(Nat.lt_clog_iff_pow_lt (by decide)).mp (show L-1<h by omega)
        have step:2^(L-1)*2=2^L:=by rw [←pow_succ,show L-1+1=L by omega]
        omega
    exact ⟨fl,rfl,lo,cases_,by change L/131072*131072≤L;omega,by change L<(L/131072+1)*131072;omega⟩

theorem fits (s m:ℕ):let l:=exp s m;let U:=limit s m
    l≤U ∧ 2^l≤U ∧ l/131072≤U:=by
  have v:2^exp s m≤limit s m:=(bounds s m).2.2
  have small:exp s m≤limit s m:=(Nat.lt_two_pow_self.le).trans v
  exact ⟨small,v,(Nat.div_le_self _ _).trans small⟩

theorem twelve (i:ℕ):(12:ℕ).testBit i=decide (i=2 ∨ i=3):=by
  by_cases lo:i<4
  · interval_cases i <;> decide
  · rw [Nat.testBit_lt_two_pow ((by decide:12<2^4).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),decide_eq_false (by omega)]

theorem prices_ (s m:ℕ):
    let l:=exp s m;let f:=l/131072
    bins s m=2^(6*short_ f) ∧ cap s m=12*2^(shift l f):=by
  let l:=exp s m;let f:=l/131072
  constructor
  · change 64^(short_ f)=2^(6*short_ f)
    rw [show 64=2^6 by decide,←pow_mul]
  · change 3*2^(l-(13*(2*f)+4))*4*2^(short_ f)=12*2^((l-(13*(2*f)+4))+short_ f)
    rw [pow_add];ring

theorem digit (s m:ℕ) (side:Bool) (j:ℕ):
    let l:=exp s m;let f:=l/131072
    (if side then cap s m else bins s m).testBit j=
      decide (if side then j=shift l f+2 ∨ j=shift l f+3 else j=6*short_ f):=by
  let l:=exp s m;let f:=l/131072
  cases side with
  | false=>change (bins s m).testBit j=decide (j=6*short_ f)
           rw [(prices_ s m).1,Nat.testBit_two_pow];simp only [f,l,eq_comm]
  | true=>change (cap s m).testBit j=decide (j=shift l f+2 ∨ j=shift l f+3)
          rw [(prices_ s m).2,Nat.testBit_mul_two_pow,twelve]
          apply Bool.eq_iff_iff.mpr;rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq];dsimp only [f,l];omega

#print axioms exactly
#print axioms digit
end Paper7.PermissionExposedScheduleNumbers
