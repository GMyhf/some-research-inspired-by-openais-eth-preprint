import Paper7.MainUniformHermiteTopology
import Paper7.MainScalarJets

/-! One fixed-width coefficient block. Its multiplication gates read the two
previous coefficient vectors, and its addition gates retain the true running
sum. The same relative addressing also permits a single additive seed. -/
noncomputable section
namespace Paper7.MainUniform.JetCompilation
open Dag NativeBinary NativeDfsControl.Files NativeHermiteMachine.Coefficients
open scoped BigOperators

def zero (W:ℕ):Dag.Atom:=.literal (encode W 0) (encode W 1)
theorem zero_value {A:Type} [CommRing A] [Algebra ℚ A] (W:ℕ) (x b:ℕ→A):(zero W).value W x b=0:=by
  have z:=read_word W (0:ℤ) (by simp);simp only [Int.cast_zero] at z
  simp [zero,Dag.Atom.value,Dag.signed,z]
theorem zero_fit (B W:ℕ):(zero W).fits B W:=⟨encode_length _,encode_length _⟩
theorem zero_legal (W m i:ℕ) (w:2≤W):(zero W).legal W m i:=by
  have four:=Nat.pow_le_pow_right (by decide:0<2) w
  have a:=read_word W (1:ℤ) (by norm_num at four ⊢;omega)
  change readSigned W (encode W 1)≠0;simp only [Int.cast_one] at a;rw [a];decide

def previous (i:ℕ):Atom→Prop| .gate j=>j < i | _=>True

theorem previous_value {A:Type} [CommRing A] [Algebra ℚ A] (W i:ℕ) (x b c:ℕ→A) (same:∀j < i,b j=c j) (a:Atom) (old:previous i a):
    a.value W x b=a.value W x c:=by cases a with|gate j=>exact same j old|input _=>rfl|literal _ _=>rfl

theorem earlier {A:Type} [CommRing A] [Algebra ℚ A] (W:ℕ) (x b:ℕ→A) (n:ℕ) (rs:List Row) (j:ℕ) (small:j < n):
    run W x n rs b j=b j:=by
  induction rs generalizing n b with
  | nil=>rfl
  | cons r rs ih=>rw [run,ih _ _ (Nat.lt_succ_of_lt small),Function.update_of_ne (Nat.ne_of_lt small)]

namespace Column

def accum (off j:ℕ):Row:=⟨false,.gate (off+2*j),.gate (off+(2*j+1))⟩
def rows (s:Row) (a b:ℕ→Atom) (off:ℕ):ℕ→List Row
  | 0=>[s]
  | j+1=>rows s a b off j++[⟨true,a j,b j⟩,accum off j]

theorem length_rows (s:Row) (a b:ℕ→Atom) (off n:ℕ):(rows s a b off n).length=2*n+1:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [rows,List.length_append,ih,List.length_cons,List.length_nil];omega

theorem exact {A:Type} [CommRing A] [Algebra ℚ A] (W:ℕ) (x bank:ℕ→A) (s:Row) (a b:ℕ→Atom) (off n:ℕ)
    (before:∀j < n,previous off (a j) ∧ previous off (b j)):
    run W x off (rows s a b off n) bank (off+2*n)=s.value W x bank+∑j∈Finset.range n,(a j).value W x bank*(b j).value W x bank:=by
  induction n with
  | zero=>simp [rows,run]
  | succ n ih=>
    let last:=off+2*n;let curr:=last+1
    let mid:=run W x off (rows s a b off n) bank
    have old:∀j < off,mid j=bank j:=earlier W x bank off (rows s a b off n)
    have refs:=before n (Nat.lt_succ_self _)
    have terms:=congrArg₂ (·*·) (previous_value W off x mid bank old _ refs.1) (previous_value W off x mid bank old _ refs.2)
    dsimp only at terms
    have prev:mid last=s.value W x bank+∑j∈Finset.range n,(a j).value W x bank*(b j).value W x bank:=ih (fun j hj=>before j (Nat.lt_succ_of_lt hj))
    rw [rows,run_append,length_rows];change run W x (off+(2*n+1)) [⟨true,a n,b n⟩,accum off n] mid (off+2*(n+1))=_
    have start:off+(2*n+1)=curr:=by dsimp [curr,last];omega
    have stopped:off+2*(n+1)=curr+1:=by dsimp [curr,last];omega
    rw [start,stopped,run,run,run,Function.update_self]
    change Function.update mid curr ((a n).value W x mid*(b n).value W x mid) last+
      Function.update mid curr ((a n).value W x mid*(b n).value W x mid) (off+(2*n+1))=_
    rw [Function.update_of_ne (show last≠curr by dsimp [curr];omega),start,Function.update_self,prev,terms,Finset.sum_range_succ];abel

theorem checked (B W m off n:ℕ) (s:Row) (a b:ℕ→Atom) (room:off+(2*n+1)≤2^B)
    (seed:s.a.fits B W ∧ s.b.fits B W ∧ s.a.legal W m off ∧ s.b.legal W m off)
    (after_:∀j < n,(a j).fits B W ∧ (b j).fits B W ∧ (a j).legal W m (off+2*j+1) ∧ (b j).legal W m (off+2*j+1)):
    Dag.Checked B W m off (rows s a b off n):=by
  induction n with
  | zero=>exact ⟨seed.1,seed.2.1,seed.2.2.1,seed.2.2.2,trivial⟩
  | succ n ih=>
    rw [rows];apply (ih (by omega) (fun j hj=>after_ j (Nat.lt_succ_of_lt hj))).append
    rw [length_rows];have v:=after_ n (Nat.lt_succ_self _)
    have yes:off+(2*n+1)=off+2*n+1:=by omega
    refine ⟨v.1,v.2.1,yes ▸ v.2.2.1,yes ▸ v.2.2.2,?_,?_,?_,?_,trivial⟩ <;>
      change _ < _ <;>omega
end Column
end Paper7.MainUniform.JetCompilation
#print axioms Paper7.MainUniform.JetCompilation.Column.exact
#print axioms Paper7.MainUniform.JetCompilation.Column.checked
