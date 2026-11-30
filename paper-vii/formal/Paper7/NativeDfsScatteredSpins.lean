import Paper7.NativeDfsFrameAccess
import Paper7.PermissionBarePrefixMachine
/-! Expand one compressed port word in its original increasing physical
order. At a retained slot the machine reads the actual bit whose
ordinal is the number of preceding live slots. All other slots are zero. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Scatter
open NativePhysicalSlots NativePhysicalSlots.Stream NativeBinary PermissionExposedCompactRank
open PermissionBarePrefixMachine PermissionExposedShiftMachine PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open NativeDfsControl.Files
open scoped Classical
attribute [local instance] Classical.propDecidable

structure Input where
  n:ℕ
  flags:Fin n→Bool
  bits:Fin (slots flags).length→Bool

def Input.size (a:Input):ℕ:=(slots a.flags).length
def Input.positions (a:Input) (j:Fin a.n):Bool:=if h:a.flags j=true then a.bits (ordinal _ j h) else false
def Input.source (a:Input):List Bool:=pair (List.ofFn a.flags) (List.ofFn a.bits)
def Input.raw (a:Input):List Bool:=List.ofFn a.bits++List.ofFn a.flags
def Input.values (a:Input):Fin 2→ℕ:=![a.size,a.n]
def Input.out (a:Input):List Bool:=List.ofFn a.positions

def narrow:Term 2:=.var 0
def total:Term 2:=.var 1
def table:Term 2:=gridA narrow total
def stride:Term 2:=wide total
def cap:Term 2:=table.plus (stride.times stride)
def test (b g w i:Term k):Rel k:=
  .and (.read (b.plus i)) (.ex b (.and (.read index) (.read (cellT g.up w.up i.up index))))
def scatterPlan:Plan 2:=times total (put (test narrow.up table.up stride.up index))

theorem ceiling (a:Input):cap.eval a.values=table.eval a.values+(a.n+1)*(a.n+1):=by
  change table.eval a.values+(stride.times stride).eval a.values=_;rw [Term.times_value];rfl

theorem spot_lt (g n i j:ℕ) (hi:i≤n) (hj:j≤n):spot g (n+1) i j<g+(n+1)*(n+1):=by
  simp only [spot,BooleanTree.Cuboid.index,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
  have bound:=(Nat.mul_le_mul_right (n+1) (show i+1≤n+1 by omega));rw [Nat.succ_mul] at bound;omega

theorem at_position (a:Input) (m:ℤ→Bool) (C:ℕ) (b n g w i:Term k) (v:Fin k→ℕ) (j:Fin a.n)
    (sz:b.eval v=a.size) (len:n.eval v=a.n) (step_:w.eval v=a.n+1) (pos:i.eval v=j.val)
    (room:b.eval v+n.eval v≤C) (area:g.eval v+(a.n+1)*(a.n+1)≤C)
    (flags:∀j:Fin a.n,m (a.size+j.val:ℕ)=a.flags j) (data:∀i:Fin a.size,m (i.val:ℕ)=a.bits i)
    (grid_:∀i≤a.n,∀j≤a.n,m (spot (g.eval v) (a.n+1) i j)=decide (j=rank (extendFlags a.flags) i)):
    (test b g w i).holds v m C↔a.positions j=true:=by
  have count:=NativePhysicalSlots.count a.flags
  change a.size≤a.n at count
  have head_:b.eval v+i.eval v<C:=by have:=j.isLt;omega
  have flag_:m (b.eval v+i.eval v:ℕ)=a.flags j:=by rw [sz,pos];exact flags j
  have entry (t:ℕ) (ht:t<a.size):
      (Rel.and (.read index) (.read (cellT g.up w.up i.up index))).holds (extend v t) m C ↔ a.bits ⟨t,ht⟩=true ∧ t=rank (extendFlags a.flags) j.val:=by
    let s:=spot (g.eval v) (a.n+1) j.val t
    have reach:s<C:=(spot_lt _ _ _ _ j.isLt.le (by omega)).trans_le area
    have at_:(cellT g.up w.up i.up index).eval (extend v t)=s:=by rw [PermissionExposedShiftMachine.located,Term.lifted,Term.lifted,Term.lifted,index_value,step_,pos]
    have tlt:t<C:=by omega
    change (index.eval _<C ∧ m (index.eval _)=true) ∧ _ ↔ _
    simp only [Rel.holds,index_value,at_,and_iff_right tlt,and_iff_right reach]
    rw [data ⟨t,ht⟩,grid_ _ j.isLt.le t (by omega),decide_eq_true_eq]
  change ((b.eval v+i.eval v<C ∧ m (b.eval v+i.eval v:ℕ)=true) ∧ ∃t<b.eval v,_ )↔_
  rw [and_iff_right head_,flag_,sz]
  by_cases live:a.flags j=true
  · rw [Input.positions,dif_pos live,and_iff_right live]
    let p:=ordinal a.flags j live
    have at_:rank (extendFlags a.flags) j.val=p.val:=by
      have rank_:=rank_ordinal a.flags p;rw [show physical a.flags p=j from occupied_ordinal ..] at rank_;exact rank_
    constructor
    · rintro ⟨t,h,hits⟩;obtain ⟨one,eq⟩:=(entry t h).mp hits
      exact (congrArg a.bits (Fin.ext (eq.trans at_): (⟨t,h⟩:Fin a.size)=p)).symm.trans one
    · intro set_;exact ⟨p.val,p.isLt,(entry p.val p.isLt).mpr ⟨set_,at_.symm⟩⟩
  · rw [Input.positions,dif_neg live];exact iff_of_false (fun h=>live h.1) (by decide)
end Paper7.NativeDfsNetwork.Scatter
#print axioms Paper7.NativeDfsNetwork.Scatter.at_position
