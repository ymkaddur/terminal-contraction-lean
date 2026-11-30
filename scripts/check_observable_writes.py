"""Independent finite oracle with state-dependent charges and a broken-write control."""
from itertools import product


def evaluate(s,schedule,masked,omit_write=False):
    trace=[]
    charge=saved=0
    for visible,token in schedule:
        successor=(s+1+token)%5
        read=(2*s-token)%7
        base=1+s%2
        cost=2+s*token
        charge+=base
        if visible or not masked:
            charge+=cost
        else:
            saved+=cost
            if omit_write:
                successor=s
        if visible:
            trace.append(read)
        s=successor
    return s,trace,charge,saved


def main():
    checked=0;witness=False
    for n in range(5):
        for schedule in product(product((False,True),(0,1)),repeat=n):
            for initial in range(5):
                state,trace,full,_=evaluate(initial,schedule,False)
                s,ys,cut,credit=evaluate(initial,schedule,True)
                assert (s,ys)==(state,trace) and full==cut+credit
                broken=evaluate(initial,schedule,True,True)
                if broken[0]!=s and broken[1]==ys:
                    for x in (0,1):
                        witness|=evaluate(broken[0],[(True,x)],False)[1]!=evaluate(s,[(True,x)],False)[1]
                checked+=1
    assert witness
    print(f"{checked} schedule/state pairs verified; a lost write changes a subsequent observable.")


if __name__=="__main__": main()
