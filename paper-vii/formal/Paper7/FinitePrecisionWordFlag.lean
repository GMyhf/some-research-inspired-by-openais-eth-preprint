import Paper7.FinitePrecisionBinaryFlag
import Paper7.FinitePrecisionEffective
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

/-! The abstract binary filtration is instantiated on the actual canonical
word table. Each level reads one input bit of a specified coordinate. -/

namespace Paper7.BinaryElimination

open FinitePrecision

variable {G:Type*} [AddCommGroup G]

namespace Flag

variable {K H J M:AddSubgroup G}

def append : {A B:AddSubgroup G}→Flag G A B→Flag G B J→Flag G A J
  | _,_,.done _,t=>t
  | _,_,.step d rest,t=>.step d (append rest t)

theorem depth_append (s:Flag G K H) (t:Flag G H J) : (s.append t).depth=s.depth+t.depth := by
  induction s with
  | done => simp [append,depth]
  | step d s ih => rw [append,depth,depth,ih];omega

def castEnds (t:Flag G K H) (hk:K=J) (hh:H=M) : Flag G J M := hk ▸ hh ▸ t

theorem depth_cast (t:Flag G K H) (hk:K=J) (hh:H=M) : (t.castEnds hk hh).depth=t.depth := by
  subst J;subst M;rfl

end Flag

def lowGroup {w:ℕ} (φ:G→+Word w) (b:ℕ) (hb:b≤w) :=
  ((narrow hb).toAddMonoidHom.comp φ).ker

theorem low_iff {w b:ℕ} (φ:G→+Word w) (hb:b≤w) (x:G) :
    x∈lowGroup φ b hb ↔ 2^b∣(φ x).val := by
  change narrow hb (φ x)=0 ↔ _
  rw [EffectivePrecision.narrow_val,ZMod.natCast_eq_zero_iff]

theorem low_zero (w:ℕ) (φ:G→+Word w) : lowGroup φ 0 (Nat.zero_le w)=⊤ := by
  ext x;rw [low_iff];simp

theorem low_full (w:ℕ) (φ:G→+Word w) : lowGroup φ w le_rfl=φ.ker := by
  ext x
  change narrow le_rfl (φ x)=0 ↔ φ x=0
  rw [EffectivePrecision.narrow_val,ZMod.natCast_zmod_val]

def readBit {w:ℕ} (b:ℕ) (hb:b+1≤w) (x:Word w) : ZMod 2 := publicShift 1 b (narrow hb x)

theorem readBit_nat {w b:ℕ} (hb:b+1≤w) (n:ℕ) : readBit b hb (n:Word w)=(n/2^b:ℕ) := by
  rw [readBit,map_natCast,EffectivePrecision.publicShift_nat]

theorem readBit_multiple {w b:ℕ} (hb:b+1≤w) (n:ℕ) : readBit b hb ((2^b*n:ℕ):Word w)=(n:ZMod 2) := by
  rw [readBit_nat,Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)]

def coordinateLevel {w:ℕ} (K:AddSubgroup G) (φ:G→+Word w) (b:ℕ) (hb:b+1≤w) :
    Level (K⊓lowGroup φ b (by omega)) (K⊓lowGroup φ (b+1) hb) where
  bit x:=readBit b hb (φ x)
  zero:=by rw [map_zero,readBit,map_zero];simp [publicShift]
  add:=by
    intro x hx y hy
    obtain ⟨u,hu⟩:=(low_iff φ (by omega:b≤w) x).mp hx.2
    obtain ⟨v,hv⟩:=(low_iff φ (by omega:b≤w) y).mp hy.2
    have ex : φ x=((2^b*u:ℕ):Word w) := by rw [←hu,ZMod.natCast_zmod_val]
    have ey : φ y=((2^b*v:ℕ):Word w) := by rw [←hv,ZMod.natCast_zmod_val]
    rw [map_add,ex,ey,←Nat.cast_add,←Nat.mul_add,readBit_multiple,readBit_multiple,readBit_multiple,Nat.cast_add]
  kernel:=by
    intro x
    change (x∈K ∧ x∈lowGroup φ (b+1) hb) ↔ (x∈K ∧ x∈lowGroup φ b _) ∧ readBit b hb (φ x)=0
    rw [low_iff,low_iff]
    have e : readBit b hb (φ x)=((φ x).val/2^b:ℕ) := by
      simpa only [ZMod.natCast_zmod_val] using readBit_nat hb (φ x).val
    rw [e,ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨hK,u,hu⟩
      rw [pow_succ,mul_assoc] at hu
      exact ⟨⟨hK,2*u,hu⟩,by rw [hu,Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)];exact dvd_mul_right _ _⟩
    · rintro ⟨⟨hK,u,hu⟩,hv⟩
      rw [hu,Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)] at hv
      obtain ⟨v,hv⟩:=hv
      exact ⟨hK,v,by rw [hu,hv,pow_succ,mul_assoc]⟩

def firstBits {w:ℕ} (K:AddSubgroup G) (φ:G→+Word w) : (b:ℕ)→(h:b≤w)→Flag G K (K⊓lowGroup φ b h)
  | 0,_=>(Flag.done K).castEnds rfl (by rw [low_zero,inf_top_eq])
  | b+1,h=>(firstBits K φ b (by omega)).append (.step (coordinateLevel K φ b h) (.done _))

theorem firstBits_depth {w:ℕ} (K:AddSubgroup G) (φ:G→+Word w) (b:ℕ) (h:b≤w) :
    (firstBits K φ b h).depth=b := by
  induction b with
  | zero => rw [firstBits,Flag.depth_cast];rfl
  | succ b ih => rw [firstBits,Flag.depth_append,ih];rfl

def allBits {w:ℕ} (K:AddSubgroup G) (φ:G→+Word w) : Flag G K (K⊓φ.ker) :=
  (firstBits K φ w le_rfl).castEnds rfl (by rw [low_full])

theorem allBits_depth {w:ℕ} (K:AddSubgroup G) (φ:G→+Word w) :
    (allBits K φ).depth=w := by rw [allBits,Flag.depth_cast,firstBits_depth]

def jointKernel {w:ℕ} (K:AddSubgroup G) : List (G→+Word w)→AddSubgroup G
  | []=>K
  | φ::fs=>jointKernel (K⊓φ.ker) fs

def jointFlag {w:ℕ} (K:AddSubgroup G) : (fs:List (G→+Word w))→Flag G K (jointKernel K fs)
  | []=>.done K
  | φ::fs=>(allBits K φ).append (jointFlag (K⊓φ.ker) fs)

theorem jointFlag_depth {w:ℕ} (K:AddSubgroup G) (fs:List (G→+Word w)) :
    (jointFlag K fs).depth=fs.length*w := by
  induction fs generalizing K with
  | nil=>simp [jointFlag,Flag.depth]
  | cons φ fs ih=>rw [jointFlag,Flag.depth_append,allBits_depth,ih,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm w]

theorem jointKernel_mem {w:ℕ} (K:AddSubgroup G) (fs:List (G→+Word w)) (x:G) :
    x∈jointKernel K fs ↔ x∈K ∧ ∀φ∈fs,φ x=0 := by
  induction fs generalizing K with
  | nil=>simp [jointKernel]
  | cons φ fs ih=>
    change x∈jointKernel (K⊓φ.ker) fs ↔ _
    rw [ih]
    simp only [AddSubgroup.mem_inf,AddMonoidHom.mem_ker,List.forall_mem_cons,and_assoc]

abbrev Table (n w:ℕ) := Fin n→Word w

def coordinate {n w:ℕ} (φ:G→+Table n w) (i:Fin n) : G→+Word w where
  toFun x:=φ x i
  map_zero':=congrFun (map_zero φ) i
  map_add' x y:=congrFun (map_add φ x y) i

def wordFlag {n w:ℕ} (φ:G→+Table n w) : Flag G ⊤ φ.ker :=
  (jointFlag ⊤ (List.ofFn (coordinate φ))).castEnds rfl (by
    ext x
    rw [jointKernel_mem]
    simp only [AddSubgroup.mem_top,true_and,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,
      AddMonoidHom.mem_ker]
    exact ⟨fun h=>funext h,fun h=>congrFun h⟩)

theorem wordFlag_depth {n w:ℕ} (φ:G→+Table n w) : (wordFlag φ).depth=n*w := by
  rw [wordFlag,Flag.depth_cast,jointFlag_depth,List.length_ofFn]

def fullTableFlag (n w:ℕ) : Flag (Table n w) ⊤ ⊥ :=
  (wordFlag (AddMonoidHom.id (Table n w))).castEnds rfl AddMonoidHom.ker_id

theorem fullTableFlag_depth (n w:ℕ) : (fullTableFlag n w).depth=n*w := by
  rw [fullTableFlag,Flag.depth_cast,wordFlag_depth]

#print axioms coordinateLevel
#print axioms wordFlag_depth
#print axioms fullTableFlag_depth

end Paper7.BinaryElimination
