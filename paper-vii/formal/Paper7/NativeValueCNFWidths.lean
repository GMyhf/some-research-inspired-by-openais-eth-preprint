import Paper7.NativeValueCNFCompactWords

/-! The minimal canonical field width of the padded formula is computed
from two bits of the genuine widened binary sum `n+3m`. No program writes
`n` on a unary tape, even if almost every declared variable is unused. -/
noncomputable section
namespace Paper7.NativeValueOracle.CNFPad
open NativeDfsControl NativeDfsControl.Files MainUniform Numbers CircuitEncoding.Code NativeDfsLeaf
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1100000

def Job.target (p:Job):ℕ:=PermissionIndexedFile.width (p.n+p.m) (2*p.m)
def Job.high (p:Job):Bool:=FiniteThreshold.digits p.room p.capacity (0:Fin (p.b+2))
def Job.next (p:Job):Bool:=FiniteThreshold.digits p.room p.capacity (1:Fin (p.b+2))

theorem target_size (p:Job):p.target=p.capacity.size:=by
  unfold Job.target PermissionIndexedFile.width
  rw [←ProbeSlots.size_eq,show p.n+p.m+2*p.m=p.capacity by unfold Job.capacity;omega]

theorem old_size (p:Job):p.b=(p.n+p.m).size:=(ProbeSlots.size_eq _).symm

theorem brackets (p:Job):p.b≤p.target ∧ p.target≤p.room:=by
  rw [target_size];constructor
  · rw [old_size];apply Nat.size_le_size;unfold Job.capacity;omega
  · exact Nat.size_le.mpr (fits p)

theorem width_choice (p:Job):p.target=if p.high then p.b+2 else if p.next then p.b+1 else p.b:=by
  have first:p.high=decide (2^(p.b+1)≤p.capacity):=rfl
  have second:p.next=decide (2^p.b≤p.capacity%2^(p.b+1)):=rfl
  rw [first,second]
  simp only [decide_eq_true_eq]
  have limits:=brackets p
  change p.b≤p.target ∧ p.target≤p.b+2 at limits
  by_cases upper:2^(p.b+1)≤p.capacity
  · rw [if_pos upper]
    have l:p.b+1<p.capacity.size:=Nat.lt_size.mpr upper
    rw [←target_size] at l;omega
  · rw [if_neg upper,Nat.mod_eq_of_lt (by omega)]
    have bound:p.capacity.size≤p.b+1:=Nat.size_le.mpr (by omega)
    rw [←target_size] at bound
    by_cases lower:2^p.b≤p.capacity
    · rw [if_pos lower]
      have a:p.b<p.capacity.size:=Nat.lt_size.mpr lower
      rw [←target_size] at a;omega
    · rw [if_neg lower]
      have a:p.capacity.size≤p.b:=Nat.size_le.mpr (by omega)
      rw [←target_size] at a;omega

theorem flag_file (high:Bool):Prints raw (fun p=>[if high then p.high else p.next]):=by
  cases high with
  | true=>
    apply ProbeRow.bitAt raw Job.room (fun p=>FiniteThreshold.digits p.room p.capacity) (fun p=>(0:Fin (p.b+2))) capacity_file
    exact constant raw []
  | false=>
    apply ProbeRow.bitAt raw Job.room (fun p=>FiniteThreshold.digits p.room p.capacity) (fun p=>(1:Fin (p.b+2))) capacity_file
    exact (constant raw [true]).congr (fun p=>by change [true]=tally (1%(p.b+2));rw [Nat.mod_eq_of_lt (by omega)];rfl)

theorem target_file:Prints raw (fun p=>tally p.target):=by
  have h:Prints raw (fun p=>[p.high]):=flag_file true
  have l:Prints raw (fun p=>[p.next]):=flag_file false
  apply (MaskFile.choose h width_file.successor.successor (MaskFile.choose l width_file.successor width_file)).congr
  intro p;rw [width_choice];cases p.high <;>cases p.next <;> rfl

theorem target_fit (p:Job):p.capacity<2^p.target:=by rw [target_size];exact Nat.lt_size_self _

theorem named_variable {α:Type} (s:α→Files.Word) (p:α→Job) (j:α→ℕ) (lim:∀x,j x≤(p x).m)
    (original:Prints s (raw∘p)) (pos:N s j):Field s (Job.target∘p) (fun x=>(p x).n+j x):=by
  have bound(x:α):(p x).n+j x<2^(p x).target:=by
    have h:=target_fit (p x);unfold Job.capacity at h;have:=lim x;omega
  exact shrink (fun x=>(brackets (p x)).2) bound
    (original.then_ (target_file.reindex p)).computes (original.computes.then_ (room_file.reindex p))
    (total_fields s p j (fun x=>by have:=lim x;omega) original pos)

end Paper7.NativeValueOracle.CNFPad
#print axioms Paper7.NativeValueOracle.CNFPad.width_choice
#print axioms Paper7.NativeValueOracle.CNFPad.target_file
#print axioms Paper7.NativeValueOracle.CNFPad.named_variable
