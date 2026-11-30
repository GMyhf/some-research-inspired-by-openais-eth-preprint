import Paper7.FinitePrecisionEffective
import Paper7.FinitePrecisionActiveWidths
/-! A common trace can consult arbitrarily many full words with typed widths.
Its paths record the genuine quotients, including those inside a shared
predecessor. Divisibility of a numerator is required on the two real runs.
A compatible finite fan-in operation uses its actual low input residues. -/
noncomputable section
namespace Paper7.OrdinaryMenuReceiver
open FinitePrecision

abbrev AgreeAt {w:ℕ} (n:ℕ) (f:Bool→Word w):Prop:=
  ∀k (h:k≤w),k≤n→narrow h (f false)=narrow h (f true)
def Compatible {m:ℕ} (width:Fin m→ℕ) (w:ℕ) (op:((i:Fin m)→Word (width i))→Word w):Prop:=
  ∀k (fit:k≤w) x y,(∀i,narrow (Nat.min_le_right k (width i)) (x i)=narrow (Nat.min_le_right k (width i)) (y i))→
    narrow fit (op x)=narrow fit (op y)

inductive Wire {I:Type} (width:I→ℕ) (value:(i:I)→Bool→Word (width i)) :
    (w:ℕ)→(Bool→Word w)→ℕ→List (List ℕ)→Prop
  | read (i:I) : Wire width value (width i) (value i) 0 [[]]
  | literal (w:ℕ) (z:Word w):Wire width value w (fun _=>z) 0 [[]]
  | operation {m:ℕ} (sizes:Fin (m+1)→ℕ) (regs:(i:Fin (m+1))→Bool→Word (sizes i))
      (loss:Fin (m+1)→ℕ) (paths:Fin (m+1)→List (List ℕ))
      (prior:∀i,Wire width value (sizes i) (regs i) (loss i) (paths i))
      (pick:Fin (m+1)) (largest:∀i,loss i≤loss pick)
      (w:ℕ) (op:((i:Fin (m+1))→Word (sizes i))→Word w) (law:Compatible sizes w op):
      Wire width value w (fun b=>op (fun i=>regs i b)) (loss pick) ((List.ofFn paths).flatten)
  | inverse {w f l paths} (prior:Wire width value w f l paths) (unit_:∀b,IsUnit (f b)):
      Wire width value w (fun b=>Ring.inverse (f b)) l paths
  | project {p w f l paths} (fit:p≤w) (prior:Wire width value w f l paths):
      Wire width value p (fun b=>narrow fit (f b)) l paths
  | divide {a w:ℕ} {f:Bool→Word (a+w)} {l:ℕ} {paths:List (List ℕ)}
      (prior:Wire width value (a+w) f l paths) (legal:∀b,2^a∣(f b).val):
      Wire width value w (fun b=>publicShift w a (f b)) (a+l) (paths.map (a::·))

variable {I:Type} {width:I→ℕ} {value:(i:I)→Bool→Word (width i)}

theorem maximum {m:ℕ} (cost:Fin (m+1)→ℕ):∃j,∀i,cost i≤cost j:=by
  classical
  obtain ⟨j,_,hj⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin (m+1))) cost Finset.univ_nonempty
  exact ⟨j,fun i=>hj i (Finset.mem_univ _)⟩

theorem Wire.actual {w f l paths} (c:Wire width value w f l paths):∃s∈paths,s.sum=l:=by
  induction c with
  | read i=>exact ⟨[],by simp,rfl⟩
  | literal w z=>exact ⟨[],by simp,rfl⟩
  | operation sizes regs loss paths prior pick largest w op law ih=>
    obtain ⟨s,mem,eq⟩:=ih pick
    exact ⟨s,List.mem_flatten.mpr ⟨paths pick,List.mem_ofFn.mpr ⟨pick,rfl⟩,mem⟩,eq⟩
  | inverse _ _ ih=>exact ih
  | project _ _ ih=>exact ih
  | @divide a w f l paths prev legal ih=>
    obtain ⟨s,mem,eq⟩:=ih
    exact ⟨a::s,List.mem_map.mpr ⟨s,mem,rfl⟩,by simp only [List.sum_cons,eq]⟩

theorem Wire.low {w f l paths} (c:Wire width value w f l paths) (b:ℕ) (inputs:∀i,AgreeAt b (value i)):
    ∀k (fit:k≤w),k+l≤b→narrow fit (f false)=narrow fit (f true):=by
  induction c with
  | read i=>exact fun k fit bound=>inputs i k fit (by omega)
  | literal w z=>exact fun _ _ _=>rfl
  | operation sizes regs loss paths prior pick largest w op law ih=>
    intro k fit bound
    apply law k fit
    intro i;exact ih i (min k (sizes i)) (Nat.min_le_right ..) (Nat.add_le_add (Nat.min_le_left ..) (largest i) |>.trans bound)
  | @inverse w f l paths prev unit_ ih=>
    intro k fit bound
    rw [EffectivePrecision.narrow_inverse fit _ (unit_ false),EffectivePrecision.narrow_inverse fit _ (unit_ true),ih k fit bound]
  | @project p w f l paths hp prev ih=>
    intro k fit bound
    have law (x:Word w):narrow fit (narrow hp x)=narrow (fit.trans hp) x:=by
      rw [EffectivePrecision.narrow_val hp, map_natCast,EffectivePrecision.narrow_val]
    exact (law _).trans ((ih k (fit.trans hp) bound).trans (law _).symm)
  | @divide a w f l paths prev legal ih=>
    intro k fit bound
    rw [EffectivePrecision.narrow_shift fit a (f false),EffectivePrecision.narrow_shift fit a (f true)]
    exact congrArg (publicShift k a) (ih (a+k) (Nat.add_le_add_left fit a) (by omega))

theorem Wire.distinguishes {w f l paths} (c:Wire width value w f l paths) (b:ℕ) (inputs:∀i,AgreeAt b (value i))
    (k:ℕ) (fit:k≤w) (ne:narrow fit (f false)≠narrow fit (f true)):
    ∃s∈paths,b<s.sum+k:=by
  obtain ⟨s,mem,eq⟩:=c.actual
  have no:=mt (c.low b inputs k fit) ne
  exact ⟨s,mem,by omega⟩
end Paper7.OrdinaryMenuReceiver
#print axioms Paper7.OrdinaryMenuReceiver.Wire.distinguishes
