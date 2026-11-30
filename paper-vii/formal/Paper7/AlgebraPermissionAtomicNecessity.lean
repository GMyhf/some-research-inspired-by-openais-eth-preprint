import Paper7.AlgebraPermissionAtomicHistory
import Paper7.AlgebraPermissionAtomicMobius

/-! Exact integer divisibility of the canonical representative of every
unique residue-ring coefficient of a legal adaptive atomic computation. -/
namespace Paper7.AtomicNecessity
open AtomicSpan AtomicArithmetic AtomicProgram AtomicHistory AtomicMobius AtomicIntegral FinitePrecision
variable {I:Type} [DecidableEq I] {w:I→ℕ}
def mu (A c:ℕ) (s:Finset (Bit w)):ℕ:=Nat.clog 2 (mass (weights idx A c) s)
def Normal (A c:ℕ) {p:ℕ} (f:Cube w→Word p):Prop:=∀s,2^min p (mu A c s)∣(coeff f s).val

theorem reduced {p h:ℕ} (hp:h≤p) {n:ℤ} (hn:(2:ℤ)^h∣n):2^h∣(n:Word p).val:=by
  obtain ⟨k,rfl⟩:=hn
  have same:(((2:ℤ)^h*k:ℤ):Word p)=((2^h*(k:Word p).val:ℕ):Word p):=by simp
  rw [same,ZMod.val_natCast]
  exact (Nat.dvd_mod_iff (pow_dvd_pow 2 hp)).mpr (dvd_mul_right ..)

theorem necessary {c D L p f} (h:Build w c D L p f):
    ∃g:Cube w→Word p,Normal L.sum c g ∧ ∀x∈D,g x=f x:=by
  obtain ⟨g,hg,agrees⟩:=history h
  refine ⟨g,?_,agrees⟩
  let V (x:Cube w):ℤ:=(g x).val
  have native_:Generated (weights idx L.sum c) V:=representative p (fun x=>ZMod.val_lt (g x)) hg
  have same:(fun x:Cube w=>(V x:Word p))=g:=by funext x;simp [V]
  have trans_:=cast (R:=Word p) V
  rw [same] at trans_
  intro s
  rw [congrFun trans_ s]
  exact reduced (min_le_left ..) ((pow_dvd_pow (2:ℤ) (min_le_right ..)).trans (integer _ native_ s))

theorem full {c L p f} (h:Build w c Set.univ L p f):Normal L.sum c f:=by
  obtain ⟨g,hg,agrees⟩:=necessary h
  exact (funext (fun x=>agrees x (Set.mem_univ _))) ▸ hg

#print axioms necessary
#print axioms full
end Paper7.AtomicNecessity
