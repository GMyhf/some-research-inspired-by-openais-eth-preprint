import Paper7.DNNFOriginalPublicBagInvocation
import Paper7.WordMultiTapeCounterScale

/-! On a closing bag delimiter, physically reserve the next disjoint
work interval, erase the two old field counters and leave bag mode. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def finish : Stmt RecordSource.Sym 9:=.seq (productAdd 3 2 1 7 8) (.seq (scaled 2 1 8 12)
  (.seq (advance 1 18) (.seq (clear 4) (.seq (clear 5) (.seq (.dec 6) (.inc 0))))))

def returnWork (a w q x : ℕ):=productTime w a+(12*(7*a+2)+1+(19+(2*q+1+(2*x+1+(1+1)))))

theorem returned (pos base a w q x : ℕ) (out : List RecordSource.Sym) :
    Does finish (small pos base a w q x 1 out) (returnWork a w q x) (small (pos+1) (next base a w) a w 0 0 0 out):=by
  let d:=base+w*(a+1)
  let e:=d+12*a
  let c:=next base a w
  have size : e+18=c:=by dsimp [e,d,c,next,stepSize];rw [Nat.succ_mul w];omega
  let S:=small pos base a w q x 1 out
  let A:=small pos d a w q x 1 out
  let B:=small pos e a w q x 1 out
  let C:=small pos c a w q x 1 out
  let D:=small pos c a w 0 x 1 out
  let E:=small pos c a w 0 0 1 out
  let F:=small pos c a w 0 0 0 out
  have h1 : Does (productAdd 3 2 1 7 8) S (productTime w a) A:=by
    have h:=multiplied S 3 2 1 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    change Does _ _ _ (S.set 1 d) at h
    simpa only [S,set_base] using h
  have h2 : Does (scaled 2 1 8 12) A (12*(7*a+2)+1) B:=by
    have h:=scaled_run A 2 1 8 12 (by decide) (by decide) (by decide) rfl
    change Does _ _ _ (A.set 1 e) at h
    simpa only [A,set_base] using h
  have h3 : Does (advance 1 18) B 19 C:=by
    have h:=advanced B 1 18;change Does _ _ _ (B.set 1 (e+18)) at h
    simpa only [B,set_base,size] using h
  have h4 : Does (clear 4) C (2*q+1) D:=by simpa only [C,set_q] using cleared C 4
  have h5 : Does (clear 5) D (2*x+1) E:=by simpa only [D,set_x] using cleared D 5
  have h6 : Does (.dec 6) E 1 F:=by
    have h : Does (.dec 6) E 1 (E.set 6 0):=Does.dec ..
    simpa only [E,set_active] using h
  have h7 : Does (.inc 0) F 1 (small (pos+1) c a w 0 0 0 out):=by
    have h : Does (.inc 0) F 1 (F.set 0 (pos+1)):=Does.inc ..
    simpa only [F,set_pos] using h
  exact Does.seq h1 (Does.seq h2 (Does.seq h3 (Does.seq h4 (Does.seq h5 (Does.seq h6 h7)))))

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.returned
