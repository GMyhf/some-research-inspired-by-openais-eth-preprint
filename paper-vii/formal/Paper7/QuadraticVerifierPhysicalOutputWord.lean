import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryView
import Paper7.CircuitLanguageFields

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary

def ones (w : ℕ):=mapRows w (fun _=>0) (fun _=>0) 1 (fun _ _=>true)
def delimiter (w : ℕ):=gate 0 0 (1+w) (fun _ _=>false)
def outputRows (w src safe : ℕ):List Row:=copyRows w src safe++ones w++[delimiter w]++copyRows w safe (2+w)
def word (xs : List Bool):=CircuitLanguages.Fields.unary xs.length++xs

theorem filled (w : ℕ) (m : ℤ→Bool):view (rows 0 m (ones w)) 1 w=List.replicate w true:=by
  rw [ones,map_disjoint _ _ _ _ _ _ (by intro i _;exact Or.inl Nat.zero_lt_one) (by intro i _;exact Or.inl Nat.zero_lt_one)]
  simp
theorem other (w j : ℕ) (m : ℤ→Bool) (outside:j<1 ∨ 1+w≤j):rows 0 m (ones w) j=m j:=map_outside _ _ _ _ _ _ _ outside

theorem packed (w src safe : ℕ) (m : ℤ→Bool) (copied:src+w≤safe) (disjoint:2+w+w≤safe):
    let R:=rows 0 m (outputRows w src safe)
    R 0=m 0 ∧ view R 1 (w+1+w)=word (view m src w):=by
  let A:=rows 0 m (copyRows w src safe);let B:=rows 0 A (ones w)
  let C:=writeRow 0 B (delimiter w);let D:=rows 0 C (copyRows w safe (2+w))
  have equality:rows 0 m (outputRows w src safe)=D:=by simp only [outputRows,Flat.rows_append,rows];rfl
  have cache:view A safe w=view m src w:=copy_value w src safe m (Or.inl copied)
  have keep (j : ℕ) (hj:2+w≤j):C j=A j:=by
    change writeRow 0 B (gate 0 0 (1+w) (fun _ _=>false)) j=A j
    rw [gate_value,if_neg (by omega)];exact other w j A (Or.inr (by omega))
  have memory_:view C safe w=view A safe w:=view_congr C A safe w (by intro i hi;exact keep _ (by omega))
  have field:view D (2+w) w=view m src w:=(copy_value w safe (2+w) C (Or.inr disjoint)).trans (memory_.trans cache)
  have noChange (j : ℕ) (hj:j<2+w):D j=C j:=copy_other _ _ _ _ _ (Or.inl hj)
  have below (j : ℕ) (hj:j<1+w):D j=B j:=by
    rw [noChange j (by omega)];change writeRow 0 B (gate 0 0 (1+w) (fun _ _=>false)) j=B j
    rw [gate_value,if_neg (by omega)]
  have header:view D 1 w=List.replicate w true:=(view_congr D B 1 w (by intro i hi;exact below _ (by omega))).trans (filled w A)
  have sep:D (1+w:ℕ)=false:=by
    rw [noChange _ (by omega)];change writeRow 0 B (gate 0 0 (1+w) (fun _ _=>false)) _=_
    rw [gate_value,if_pos rfl]
  have initial:D 0=m 0:=(below 0 (by omega)).trans ((other w 0 A (Or.inl Nat.zero_lt_one)).trans (copy_other w src safe 0 m (Or.inl (by omega))))
  rw [equality];refine ⟨initial,?_⟩
  change view D 1 (w+1+w)=_
  rw [show w+1+w=w+(w+1) by omega,view_append,header,show w+1=1+w by omega,view_append]
  have single:view D (1+w) 1=[false]:=by change D (1+w:ℕ)::[]=[false];rw [sep]
  rw [single,show 1+w+1=2+w by omega,field]
  simp [word,CircuitLanguages.Fields.unary,view_length]

def onesT (W : Term k):=mapTemplate W (.constant 0) (.constant 0) (.constant 1) (fun _ _=>true)
def records (W src safe : Term k):Family k:=.seq (copyTemplate W src safe) (.seq (onesT W)
    (.seq (gateTemplate (.constant 0) (.constant 0) ((.constant 1 : Term k).plus W) (fun _ _=>false))
      (copyTemplate W safe ((.constant 2 : Term k).plus W))))

theorem printed (W src safe : Term k) (v : Fin k→ℕ):(records W src safe).rows v=outputRows (W.eval v) (src.eval v) (safe.eval v):=by
  simp only [records,Family.rows,copy_template,onesT,map_template,gateTemplate,ones,delimiter,outputRows,gate,Term.plus,Term.eval,Bin.eval,List.append_assoc]

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported.packed

