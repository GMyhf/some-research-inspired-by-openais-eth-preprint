import Paper7.NativeDfsMaskedWeights
import Paper7.NativeDfsAddressDigits
import Paper7.NativeGraphPacketSymbols

/-! The two original packet labels determine every disabled tile. The
high/low half of a residue swaps the two labels, preserving equality. -/
namespace Paper7.NativeDfsBudget.Masked
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphTable NativeGraphLabels
open Original Rectangle Bank ModeLabels SelectedRows
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField PermissionBareRecordRelation

theorem enabled_iff (s:Symbols B G) (p:Fin B) (r:Tile d):Enabled s (p,r)↔s p false≠s p true:=by
  change s p (digit d r.val)≠s p (!(digit d r.val))↔_
  cases digit d r.val <;>simp [ne_comm]

theorem weight_at (s:Symbols B G) (n:ℕ) (p:Fin B) (r:Tile d) (j:Fin n):
    weight (on s d) (indexOf p r j)=if s p false≠s p true then j.val+1 else n+1:=by
  simp only [weight,on,indexOf,Equiv.symm_apply_apply,decide_eq_true_eq,enabled_iff,labeled]

theorem stored_iff (s:Symbols B G) (d n q a:ℕ):
    data q (weights (on s d) n) a↔∃(p:Fin B) (r:Tile d) (j:Fin n),a=weightsAt q (indexOf p r j).val (if s p false≠s p true then j.val+1 else n+1):=by
  constructor
  · rintro ⟨i,w,source,loc⟩;obtain ⟨small,eq⟩:=List.getElem?_eq_some_iff.mp source
    let e:Fin ((B*2^(d+1))*n):=⟨i,by simpa only [weights,List.length_ofFn] using small⟩
    let t:=finProdFinEquiv.symm e;let p:=finProdFinEquiv.symm t.1
    have idx:indexOf p.1 p.2 t.2=e:=by change finProdFinEquiv (finProdFinEquiv p,t.2)=_;rw [Equiv.apply_symm_apply];exact finProdFinEquiv.apply_symm_apply _
    refine ⟨p.1,p.2,t.2,?_⟩;rw [←weight_at,idx,loc]
    have wv:weight (on s d) e=w:=by simpa only [weights,List.getElem_ofFn] using eq
    rw [wv]
  · rintro ⟨p,r,j,rfl⟩;let e:=indexOf p r j
    refine ⟨e.val,_,List.getElem?_eq_some_iff.mpr ⟨by simp only [weights,List.length_ofFn];exact e.isLt,?_⟩,rfl⟩
    simpa only [weights,List.getElem_ofFn] using weight_at s n p r j

def same (a b:PermissionBarePhysicalField.Field k):Rel k:=.ex a.limit (.and a.test b.test)
theorem same_ (a b:PermissionBarePhysicalField.Field k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap x y:ℕ)
    (A:Exact a v m cap x) (B:Exact b v m cap y):(same a b).holds v m cap↔x=y:=by
  change (∃z<a.limit.eval v,a.test.holds (extend v z) m cap ∧ b.test.holds (extend v z) m cap)↔_
  simp only [A.2,B.2];exact ⟨fun ⟨_,_,e,h⟩=>e.symm.trans h,fun e=>⟨x,A.1,rfl,e⟩⟩

def cross (P:Ports k) (b u p d:Term k):Rel k:=.not (same (digitField false P b u p d) (digitField true P b u p d))
theorem crosses (P:Ports k) (b u p d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin W_) (ready:Ready P v m C a x y) (grid:Powers m (b.eval v) (u.eval v) C)
    (fits:W a≤u.eval v) (j:Fin (packets (graphTag x y a))) (coord:Fin a) (pin:p.eval v=j.val) (di:d.eval v=coord.val):
    (cross P b u p d).holds v m C↔labels (graphTag x y a) j false coord≠labels (graphTag x y a) j true coord:=by
  have l:=symbol_read false P b u p d v m C x y ready grid fits j coord pin di
  have r:=symbol_read true P b u p d v m C x y ready grid fits j coord pin di
  exact not_congr ((same_ _ _ _ _ _ _ _ l r).trans Fin.val_inj)
end Paper7.NativeDfsBudget.Masked
#print axioms Paper7.NativeDfsBudget.Masked.stored_iff
#print axioms Paper7.NativeDfsBudget.Masked.crosses
