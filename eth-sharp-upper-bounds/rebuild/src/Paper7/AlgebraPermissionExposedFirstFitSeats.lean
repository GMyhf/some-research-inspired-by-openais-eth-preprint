import Paper7.AlgebraPermissionExposedFirstFitOwners
import Paper7.FinitePrecisionExposingCapacity

/-! Translate the first-fit row, column and within-class ordinal to
the actual ordered pair of public words and the actual four-seat
segment. Only the two prescribed zero digits precede each short word. -/
namespace Paper7.PermissionExposedFirstFit
open SourceSeats ExposureSeats
abbrev labels (k:ℕ):=64^k
abbrev reserveCount (k b:ℕ):=b*4*2^k

def label (k:ℕ) (i:Fin (labels k)):Word (k+2) 64:=
  prepend 0 0 (finFunctionFinEquiv.symm i)
theorem label_injective (k:ℕ):Function.Injective (label k):=by
  intro a b h
  apply finFunctionFinEquiv.symm.injective
  simpa only [label,strip_prepend] using congrArg (strip (k:=k)) h

def within (k b:ℕ):Fin (reserveCount k b)≃Copies b×Slot k:=
  (finProdFinEquiv:Fin (b*4)×Fin (2^k)≃_).symm.trans
    (Equiv.prodCongr (finProdFinEquiv:Fin b×Fin 4≃_).symm (Equiv.refl _))

def seatOf (k b:ℕ) (r c:Fin (labels k)) (z:Fin (reserveCount k b)):Segment k 64 b:=
  (segmentChart k 64 b).symm ((label k r,label k c),within k b z)
theorem coordinates (k b:ℕ) (r c:Fin (labels k)) (z:Fin (reserveCount k b)):
    cell (seat (seatOf k b r c z) 0)=(label k r,label k c):=
  congrArg Prod.fst ((segmentChart k 64 b).apply_symm_apply _)

theorem distinct (k b:ℕ) (r c r' c':Fin (labels k)) (z z':Fin (reserveCount k b))
    (h:seatOf k b r c z=seatOf k b r' c' z'):r=r' ∧ c=c' ∧ z=z':=by
  obtain ⟨h1,h2⟩:=Prod.mk.inj ((segmentChart k 64 b).symm.injective h)
  obtain ⟨hr,hc⟩:=Prod.mk.inj h1
  exact ⟨label_injective _ hr,label_injective _ hc,(within k b).injective h2⟩

theorem actual_owner {n s q:ℕ} [NeZero q] (o:Fin n×Bool→Fin s) (i:Fin n) (a:Bool):
    owner (ends (q:=q) o i.val) a=bucket (o (i,a)):=by
  cases a <;> simp [ends,i.isLt,owner]

def assignment (k b D:ℕ) {n s:ℕ} (o:Fin n×Bool→Fin s)
    (degree:∀v,Fintype.card {a:Fin n×Bool // o a=v}≤D)
    (room:D*(s/labels k+1)+D*(s/labels k+1)<(reserveCount k b-1)*labels k):
    Fin n×Bool↪Segment k 64 b where
  toFun x:=let es:=ends (q:=labels k) o;let R:=reserveCount k b
           seatOf k b (owner (es x.1.val) x.2) (color R es x.1.val) ⟨ordinal R es x.1.val x.2,
             ordinal_lt R _ _ es _ room (fun r=>((monotone_mass es r) x.1.isLt).trans (sparse o D degree r))⟩
  inj' :=by
    rintro ⟨i,a⟩ ⟨j,c⟩ h
    obtain ⟨rows,cols,z⟩:=distinct k b _ _ _ _ _ _ h
    have eq:((i.val,a):ℕ×Bool)=(j.val,c):=injective _ _ (Prod.ext rows (Prod.ext cols (congrArg Fin.val z)))
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (congrArg (fun p:ℕ×Bool=>p.2) eq)

theorem assigned (k b D:ℕ) {n s:ℕ} (o:Fin n×Bool→Fin s)
    (degree:∀v,Fintype.card {a:Fin n×Bool // o a=v}≤D)
    (room:D*(s/labels k+1)+D*(s/labels k+1)<(reserveCount k b-1)*labels k) (x:Fin n×Bool):
    cell (seat (assignment k b D o degree room x) 0)=
      (label k (bucket (o x)),label k (color (reserveCount k b) (ends o) x.1.val)):=by
  obtain ⟨i,a⟩:=x
  exact (coordinates _ _ _ _ _).trans (congrArg (fun r=>(label k r,_)) (actual_owner o i a))

#print axioms assignment
#print axioms assigned
end Paper7.PermissionExposedFirstFit
