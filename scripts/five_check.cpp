// An independent direct check of the five-mark counterexample. No input files.
// Ada Folio & Andre N., Pan Arabica Systems
#include <array>
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif

using Mask=std::uint32_t;
Mask b(int i){assert(i>=0 && i<32);return Mask(1)<<i;}
int pop(Mask x){return __builtin_popcount(x);}
Mask set(std::initializer_list<int> L){Mask s=0;for(int i:L)s|=b(i);return s;}
using System=std::vector<Mask>;
Mask vertices(const System& g){Mask r=0;for(auto e:g)r|=e;return r;}
void display(Mask x){
    for(int i=0;i<30;i++)if(x&b(i))std::cout<<" "<<i;
}
struct Val {int t; std::uint64_t count; Mask witness;};
// State after i choices: which constraints have been hit. Discard a state
// only if an unhit constraint is entirely behind the frontier. Among equal
// states keep minimum size and add multiplicities at equality.
Val solve(const System& g){
    std::array<Mask,30> touch{};
    for(int i=0;i<30;i++)
        for(int j=0;j<(int)g.size();j++)if(g[j]&b(i))touch[i]|=b(j);
    std::map<Mask,Val> dp;
    dp.emplace(0,Val{0,1,0});
    Mask full=b(g.size())-1;
    for(int i=0;i<30;i++){
        std::map<Mask,Val> next;
        Mask still=0;
        for(int j=i+1;j<30;j++)still|=touch[j];
        for(const auto& [covered,old]:dp){
            for(int add:{0,1}){
                Mask y=covered|(add?touch[i]:0);
                if((y|still)!=full)continue;
                Val nu{old.t+add,old.count,old.witness|(add?b(i):0)};
                auto [it,fresh]=next.emplace(y,nu);
                if(!fresh){
                    if(nu.t<it->second.t)it->second=nu;
                    else if(nu.t==it->second.t)it->second.count+=nu.count;
                }
            }
        }
        dp.swap(next);
    }
    assert(dp.size()==1);
    auto x=dp.at(full);
    assert(pop(x.witness)==x.t);
    for(Mask e:g)assert(e&x.witness);
    return x;
}

int main(){
    System atom={set({0,1,2}),set({1,3,7}),set({5,6,7}),set({4,5,8}),
                 set({2,7,8}),set({3,4,9}),set({6,8,9})};
    assert(solve(atom).t==4);
    System g;
    for(int offset:{0,10,20})for(Mask e:atom)g.push_back(e<<offset);
    g.push_back(set({1,11,21}));
    Mask mark=set({0,2,10,12,20});
    System req={set({0}),set({2,10}),set({12,20})};
    assert(g.size()==22 && vertices(g)==b(30)-1 && pop(mark)==5 && vertices(req)==mark);
    std::array<Mask,30> adj{};
    std::array<int,30> degree{};
    for(Mask e:g){
        assert(pop(e)==3);
        for(int i=0;i<30;i++)if(b(i)&e){
            assert((adj[i]&e)==0 || (adj[i]&e)==b(i));
            adj[i]|=e;degree[i]++;
        }
        for(int k:{1,2})assert((e&req[k])!=req[k]);
    }
    Mask eligible=0;
    for(int i=0;i<30;i++){
        assert(1<=degree[i] && degree[i]<=3);
        if(b(i)&mark)assert(degree[i]<=2);
        if(degree[i]==1)eligible|=b(i);
        if(degree[i]!=2)continue;
        std::vector<int> pairs;
        for(Mask e:g)if(e&b(i)){
            Mask through=0;
            for(int j=0;j<30;j++)if(i!=j && (e&b(j)))through|=adj[j];
            pairs.push_back(through);
        }
        if((pairs[0]&pairs[1])==int(b(i)))eligible|=b(i);
    }
    assert(eligible==set({0,10,20}) && !(adj[0]&adj[10]) && !(adj[0]&adj[20]) && !(adj[10]&adj[20]));
    // Every nonempty edge subfamily must have at least two distinct
    // marked or externally shared vertices. Also test cut-freeness of
    // each individual ten and connectedness of the entire system.
    Mask all=b(g.size())-1;
    std::vector<Mask> v(all+1);
    for(Mask i=1;i<=all;i++)v[i]=v[i&(i-1)]|g[__builtin_ctz(i)];
    Mask cuts=0;
    std::uint64_t checked=0,sets5=0;
    for(Mask i=1;i<=all;i++){
        Mask a=v[i],r=v[all^i];
        assert(pop(a)>pop(i)); // in particular, no cubic component
        assert(pop(a&(r|mark))>=2);
        if(i!=all){
            assert(a&r);
            if(pop(a&r)==1)cuts|=a&r;
        }
        if(i<127)assert(pop(a&v[127^i])>=2);
        ++checked;
        if(pop(i)==5){
            ++sets5;
            // Any F7 has five edges on seven vertices with no degree-one vertex.
            if(pop(a)==7){
                bool leaf=false;
                for(int x=0;x<30;x++)if(a&b(x)){
                    int incident=0;
                    for(Mask z=i;z;z&=z-1)incident+=!!(b(x)&g[__builtin_ctz(z)]);
                    if(incident==1)leaf=true;
                }
                assert(leaf);
            }
        }
    }
    assert(cuts==set({1,11,21}));
    std::cout<<"nonempty subfamilies "<<checked<<", five-edge tests "<<sets5<<", cuts";
    display(cuts);
    std::cout<<", eligible";display(eligible);std::cout<<'\n';
    for(Mask i=0;i<8;i++){
        System t=g;
        for(int j=0;j<3;j++)if(i&b(j))t.push_back(req[j]);
        auto x=solve(t);
        std::cout<<"demand mask "<<i<<", minimum "<<x.t<<", number "<<x.count<<", witness";
        display(x.witness);std::cout<<'\n';
        if(!i)assert(x.count==29078);
        assert(x.t==(i==7?13:12));
    }
    int z=18*30+15*22+10-73*solve(g).t;
    int E=9*z-2*pop(eligible)+45*(pop(mark)-2);
    assert(E==165);
    std::cout<<"PASS E = "<<E<<". Every proper subset of the demands can be served.\n";
}
