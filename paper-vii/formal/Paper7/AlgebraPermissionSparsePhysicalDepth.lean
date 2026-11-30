import Paper7.AlgebraPermissionSparseControlled
import Paper7.AlgebraNativePortReceiver

/-! The one-scalar lower bound on the genuinely crossed pairs of one
physical source cut. Counts and existence share the full original grid.
Sender words may encode their side by any integers, however sparse. -/
namespace Paper7.SparsePhysicalDepth
open Finset CopyCuts NativePortGrid CorrelatedDegree FinitePrecision SparseSchedule SparseControlPhase
open TruncatedProbeMenu (Base reduce)
open scoped Classical
variable {S:Type} [Fintype S] [Nonempty S] [DecidableEq S]

theorem full (z:S→ℤ) (c:ℕ) (L:List ℕ) (F:Matrix S S (Word 1))
    (det:F.det=1) (code:∀y,Controlled (fun _:Unit=>z) c L 1 (fun s=>F s y)):
    Fintype.card S≤2*2^(c*(L.length+1))*bound 2 (max 1 c+L.sum) L:=by
  have input (_:Unit):∃P:Polynomial Base,∀s,(z s:Base)=P.eval (z s:Base):=⟨Polynomial.X,by simp⟩
  obtain ⟨lim,model⟩:=SparseControlled.features (L:=L) (c:=c) (p:=1) (fun s=>(z s:Base)) input (by decide)
  choose d hd using fun y=>model _ (code y)
  let A:=base (fun s=>(z s:Base)) c (max 1 c) L
  let T:=SparseScalar.Key A (2*1)
  let U:Matrix S T (Word 1):=fun s m=>reduce 1 (SparseScalar.left A _ s m)
  let V:Matrix T S (Word 1):=fun m y=>d y m
  have eq_:F=U*V:=by ext s y;exact hd y s
  letI:Nontrivial (Word 1):=inferInstanceAs (Nontrivial (ZMod 2))
  have unit:IsUnit F:=F.isUnit_iff_isUnit_det.mpr (det ▸ isUnit_one)
  have rank:=Matrix.rank_of_isUnit F unit
  rw [←rank,eq_];exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans (by simpa [T,A] using lim))

variable {N k K m:ℕ} (large:2≤N) (fit:4*k≤N) (σ:Equiv.Perm (Fin N))
  (pick:Fin k→Bool→Fin 3) (rep:Edge N→Fin K) (root:Fin N) (cut:Port N K→Bool) (ι:Fin m↪Fin k)
  (cross:∀i,cut (SwitchDigitCNF.pin large fit σ pick rep (ι i) false)≠cut (SwitchDigitCNF.pin large fit σ pick rep (ι i) true))

include cross in
theorem physical (msg:Side cut false→ℤ) (c:ℕ) (L:List ℕ) (decision:Bool)
    (code:∀y:Side cut true,Controlled (fun _:Unit=>msg) c L 1
      (fun x=>(answer root decision (fill cut x y):Word 1))):
    2^m≤2*2^(c*(L.length+1))*bound 2 (max 1 c+L.sum) L:=by
  let F:Matrix (Fin m→Bool) (Fin m→Bool) (Word 1):=
    (Int.castRingHom (Word 1)).mapMatrix (matrix large fit σ pick rep root cut ι decision)
  have det:F.det=1:=by change ((Int.castRingHom (Word 1)).mapMatrix _).det=1;rw [←RingHom.map_det,determinant large fit σ pick rep root cut ι cross,map_one]
  let z (x:Fin m→Bool):=msg (half large fit σ pick rep cut ι false x)
  have programs (y:Fin m→Bool):Controlled (fun _:Unit=>z) c L 1 (fun x=>F x y):=by
    have h:=(code (half large fit σ pick rep cut ι true y)).restrict (half large fit σ pick rep cut ι false)
    have eq_:(fun x=>F x y)=(fun x=>(answer root decision (grid large fit σ pick rep cut ι x y):Word 1)):=by
      funext x;change ((PermissionFourDeterminant.sample decision (countCNF root (grid large fit σ pick rep cut ι x y)):ℤ):Word 1)=_
      simp only [Int.cast_natCast,answer]
    rw [eq_];simpa only [assembly,z] using h
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using full z c L F det programs

theorem peak (L:List ℕ) (P A:ℕ) (h:∀a∈L,a≤A):bound 2 P L≤(1+2*A*P)^L.length:=by
  induction L with
  | nil=>simp [bound]
  | cons a L ih=>
    have ha:a≤A:=h a (by simp)
    have ht:=ih (fun i hi=>h i (by simp [hi]))
    simpa only [bound,List.map_cons,List.prod_cons,List.length_cons,pow_succ',show 2*(2-1)=2 by decide] using
      Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_right P (Nat.mul_le_mul_left 2 ha)) _) ht

theorem logarithm (c m:ℕ) (L:List ℕ) (A:ℕ) (caps:∀a∈L,a≤A)
    (price:2^m≤2*2^(c*(L.length+1))*bound 2 (max 1 c+L.sum) L):
    m≤1+c*(L.length+1)+L.length*Nat.clog 2 (1+2*A*(max 1 c+L.sum)):=by
  let P:=max 1 c+L.sum
  have factor:=peak L P A caps
  have scale:=Nat.le_pow_clog (by decide:1<2) (1+2*A*P)
  apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
  rw [pow_add,pow_add,pow_one,show L.length*Nat.clog 2 (1+2*A*(max 1 c+L.sum))=Nat.clog 2 (1+2*A*(max 1 c+L.sum))*L.length by ring,
    pow_mul 2 (Nat.clog 2 (1+2*A*(max 1 c+L.sum))) L.length]
  exact price.trans (Nat.mul_le_mul_left _ (factor.trans (Nat.pow_le_pow_left scale _)))

#print axioms full
#print axioms physical
#print axioms logarithm
end Paper7.SparsePhysicalDepth
